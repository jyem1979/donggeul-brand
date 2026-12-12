window.DGQR = (function () {
    var EXP = new Array(256), LOG = new Array(256);
    (function () {
      var x = 1;
      for (var i = 0; i < 255; i++) {
        EXP[i] = x; LOG[x] = i;
        x <<= 1;
        if (x & 0x100) x ^= 0x11d;
      }
      EXP[255] = EXP[0];
    })();
    function mul(a, b) {
      if (a === 0 || b === 0) return 0;
      return EXP[(LOG[a] + LOG[b]) % 255];
    }
    // [count, totalCodewords, dataCodewords] x n  for L, M, Q, H
    var RS = {
      1: [[1, 26, 19], [1, 26, 16], [1, 26, 13], [1, 26, 9]],
      2: [[1, 44, 34], [1, 44, 28], [1, 44, 22], [1, 44, 16]],
      3: [[1, 70, 55], [1, 70, 44], [2, 35, 17], [2, 35, 13]],
      4: [[1, 100, 80], [2, 50, 32], [2, 50, 24], [4, 25, 9]],
      5: [[1, 134, 108], [2, 67, 43], [2, 33, 15, 2, 34, 16], [2, 33, 11, 2, 34, 12]],
      6: [[2, 86, 68], [4, 43, 27], [4, 43, 19], [4, 43, 15]]
    };
    var ALIGN = { 1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34] };
    var ECL_BITS = { L: 1, M: 0, Q: 3, H: 2 };
    var ECL_INDEX = { L: 0, M: 1, Q: 2, H: 3 };

    function utf8(str) {
      var out = [];
      for (var i = 0; i < str.length; i++) {
        var c = str.charCodeAt(i);
        if (c < 0x80) out.push(c);
        else if (c < 0x800) { out.push(0xc0 | (c >> 6), 0x80 | (c & 63)); }
        else if (c >= 0xd800 && c <= 0xdbff) {
          var c2 = str.charCodeAt(++i);
          var cp = 0x10000 + ((c - 0xd800) << 10) + (c2 - 0xdc00);
          out.push(0xf0 | (cp >> 18), 0x80 | ((cp >> 12) & 63), 0x80 | ((cp >> 6) & 63), 0x80 | (cp & 63));
        } else { out.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63)); }
      }
      return out;
    }

    function BitBuffer() { this.buf = []; this.length = 0; }
    BitBuffer.prototype.put = function (num, len) {
      for (var i = 0; i < len; i++) this.putBit(((num >>> (len - i - 1)) & 1) === 1);
    };
    BitBuffer.prototype.putBit = function (bit) {
      var idx = Math.floor(this.length / 8);
      if (this.buf.length <= idx) this.buf.push(0);
      if (bit) this.buf[idx] |= (0x80 >>> (this.length % 8));
      this.length++;
    };

    function blocksOf(arr) {
      var out = [];
      for (var i = 0; i + 2 < arr.length; i += 3) {
        out.push({ count: arr[i], total: arr[i + 1], data: arr[i + 2] });
      }
      return out;
    }
    function dataCount(blocks) {
      return blocks.reduce(function (s, b) { return s + b.count * b.data; }, 0);
    }
    function totalCount(blocks) {
      return blocks.reduce(function (s, b) { return s + b.count * b.total; }, 0);
    }

    function rsEncode(data, ecLen) {
      var gen = [1];
      for (var i = 0; i < ecLen; i++) {
        var next = new Array(gen.length + 1).fill(0);
        for (var j = 0; j < gen.length; j++) {
          next[j] ^= gen[j];
          next[j + 1] ^= mul(gen[j], EXP[i]);
        }
        gen = next;
      }
      var res = new Array(ecLen).fill(0);
      for (var d = 0; d < data.length; d++) {
        var factor = data[d] ^ res[0];
        res.shift(); res.push(0);
        if (factor !== 0) {
          for (var k = 0; k < ecLen; k++) res[k] ^= mul(gen[k + 1], factor);
        }
      }
      return res;
    }

    function encodeData(bytes, version, blocks) {
      var bb = new BitBuffer();
      bb.put(4, 4); // byte mode
      bb.put(bytes.length, version < 10 ? 8 : 16);
      for (var i = 0; i < bytes.length; i++) bb.put(bytes[i], 8);

      var totalData = dataCount(blocks);
      var capBits = totalData * 8;
      var term = Math.min(4, capBits - bb.length);
      for (var t = 0; t < term; t++) bb.putBit(false);
      while (bb.length % 8 !== 0) bb.putBit(false);
      var data = bb.buf.slice();
      var pad = [0xEC, 0x11], pi = 0;
      while (data.length < totalData) { data.push(pad[pi % 2]); pi++; }
      data = data.slice(0, totalData);

      var dcArr = [], ecArr = [], offset = 0;
      blocks.forEach(function (b) {
        for (var n = 0; n < b.count; n++) {
          var chunk = data.slice(offset, offset + b.data);
          offset += b.data;
          dcArr.push(chunk);
          ecArr.push(rsEncode(chunk, b.total - b.data));
        }
      });
      var out = [];
      var maxData = Math.max.apply(null, blocks.map(function (b) { return b.data; }).concat(dcArr.map(function (c) { return c.length; })));
      for (var i2 = 0; i2 < maxData; i2++) {
        for (var b2 = 0; b2 < dcArr.length; b2++) if (i2 < dcArr[b2].length) out.push(dcArr[b2][i2]);
      }
      var maxEc = ecArr.length ? ecArr[0].length : 0;
      for (var j2 = 0; j2 < maxEc; j2++) {
        for (var b3 = 0; b3 < ecArr.length; b3++) out.push(ecArr[b3][j2]);
      }
      return out;
    }

    function setupFinder(mod, row, col) {
      var n = mod.length;
      for (var r = -1; r <= 7; r++) {
        if (row + r < 0 || row + r >= n) continue;
        for (var c = -1; c <= 7; c++) {
          if (col + c < 0 || col + c >= n) continue;
          var dark = (r >= 0 && r <= 6 && (c === 0 || c === 6)) ||
            (c >= 0 && c <= 6 && (r === 0 || r === 6)) ||
            (r >= 2 && r <= 4 && c >= 2 && c <= 4);
          mod[row + r][col + c] = dark;
        }
      }
    }
    function setupTiming(mod) {
      var n = mod.length;
      for (var i = 8; i < n - 8; i++) {
        if (mod[i][6] === null) mod[i][6] = (i % 2 === 0);
        if (mod[6][i] === null) mod[6][i] = (i % 2 === 0);
      }
    }
    function setupAlign(mod, version) {
      var pos = ALIGN[version] || [];
      for (var i = 0; i < pos.length; i++) {
        for (var j = 0; j < pos.length; j++) {
          var row = pos[i], col = pos[j];
          if (mod[row][col] !== null) continue;
          for (var r = -2; r <= 2; r++) {
            for (var c = -2; c <= 2; c++) {
              mod[row + r][col + c] = (r === -2 || r === 2 || c === -2 || c === 2 || (r === 0 && c === 0));
            }
          }
        }
      }
    }
    function bchTypeInfo(data) {
      var G15 = 0x537, G15_MASK = 0x5412;
      var d = data << 10;
      function digit(v) { var n = 0; while (v !== 0) { n++; v >>>= 1; } return n; }
      while (digit(d) - digit(G15) >= 0) d ^= (G15 << (digit(d) - digit(G15)));
      return ((data << 10) | d) ^ G15_MASK;
    }
    function setupTypeInfo(mod, eclIndex, mask, test) {
      var n = mod.length;
      var bits = bchTypeInfo((ECL_BITS[['L', 'M', 'Q', 'H'][eclIndex]] << 3) | mask);
      for (var i = 0; i < 15; i++) {
        var v = !test && ((bits >> i) & 1) === 1;
        if (i < 6) mod[i][8] = v;
        else if (i < 8) mod[i + 1][8] = v;
        else mod[n - 15 + i][8] = v;
      }
      for (var j = 0; j < 15; j++) {
        var w = !test && ((bits >> j) & 1) === 1;
        if (j < 8) mod[8][n - j - 1] = w;
        else if (j < 9) mod[8][15 - j - 1 + 1] = w;
        else mod[8][15 - j - 1] = w;
      }
      mod[n - 8][8] = !test;
    }
    function maskFn(mask, i, j) {
      switch (mask) {
        case 0: return (i + j) % 2 === 0;
        case 1: return i % 2 === 0;
        case 2: return j % 3 === 0;
        case 3: return (i + j) % 3 === 0;
        case 4: return (Math.floor(i / 2) + Math.floor(j / 3)) % 2 === 0;
        case 5: return ((i * j) % 2) + ((i * j) % 3) === 0;
        case 6: return (((i * j) % 2) + ((i * j) % 3)) % 2 === 0;
        default: return (((i + j) % 2) + ((i * j) % 3)) % 2 === 0;
      }
    }
    function mapData(mod, data, mask) {
      var n = mod.length, inc = -1, row = n - 1, bitIndex = 7, byteIndex = 0;
      for (var col = n - 1; col > 0; col -= 2) {
        if (col === 6) col--;
        for (;;) {
          for (var c = 0; c < 2; c++) {
            if (mod[row][col - c] === null) {
              var dark = false;
              if (byteIndex < data.length) dark = ((data[byteIndex] >>> bitIndex) & 1) === 1;
              if (maskFn(mask, row, col - c)) dark = !dark;
              mod[row][col - c] = dark;
              bitIndex--;
              if (bitIndex === -1) { byteIndex++; bitIndex = 7; }
            }
          }
          row += inc;
          if (row < 0 || row >= n) { row -= inc; inc = -inc; break; }
        }
      }
    }
    function penalty(mod) {
      var n = mod.length, score = 0, i, j, k;
      // rule 1
      for (i = 0; i < n; i++) {
        var runR = 1, runC = 1;
        for (j = 1; j < n; j++) {
          if (mod[i][j] === mod[i][j - 1]) runR++; else { if (runR >= 5) score += 3 + (runR - 5); runR = 1; }
          if (mod[j][i] === mod[j - 1][i]) runC++; else { if (runC >= 5) score += 3 + (runC - 5); runC = 1; }
        }
        if (runR >= 5) score += 3 + (runR - 5);
        if (runC >= 5) score += 3 + (runC - 5);
      }
      // rule 2
      for (i = 0; i < n - 1; i++) {
        for (j = 0; j < n - 1; j++) {
          var v = mod[i][j];
          if (v === mod[i][j + 1] && v === mod[i + 1][j] && v === mod[i + 1][j + 1]) score += 3;
        }
      }
      // rule 3
      var p1 = [true, false, true, true, true, false, true, false, false, false, false];
      var p2 = [false, false, false, false, true, false, true, true, true, false, true];
      function matches(get, start) {
        for (var q = 0; q < 11; q++) if (get(start + q) !== p1[q] && get(start + q) !== p2[q]) return false;
        return true;
      }
      for (i = 0; i < n; i++) {
        for (j = 0; j <= n - 11; j++) {
          if (matches(function (x) { return mod[i][x]; }, j)) score += 40;
          if (matches(function (x) { return mod[x][i]; }, j)) score += 40;
        }
      }
      // rule 4
      var dark = 0;
      for (i = 0; i < n; i++) for (j = 0; j < n; j++) if (mod[i][j]) dark++;
      score += Math.floor(Math.abs((dark * 100) / (n * n) - 50) / 5) * 10;
      return score;
    }

    function matrix(text, eclName) {
      return build(text, eclName, false);
    }
    function all(text, eclName) {
      return build(text, eclName, true);
    }
    function build(text, eclName, returnAll) {
      var bytes = utf8(text);
      var ei = ECL_INDEX[eclName] || 1;
      var version = 0, blocks = null;
      for (var v = 1; v <= 6; v++) {
        var b = blocksOf(RS[v][ei]);
        var need = 4 + (v < 10 ? 8 : 16) + bytes.length * 8;
        if (need <= dataCount(b) * 8) { version = v; blocks = b; break; }
      }
      if (!version) throw new Error('data too long');
      var data = encodeData(bytes, version, blocks);
      var n = version * 4 + 17;
      var base = [];
      for (var i = 0; i < n; i++) base.push(new Array(n).fill(null));
      setupFinder(base, 0, 0);
      setupFinder(base, n - 7, 0);
      setupFinder(base, 0, n - 7);
      setupAlign(base, version);
      setupTiming(base);
      setupTypeInfo(base, ei, 0, true);

      var best = null, allMasks = [];
      for (var m = 0; m < 8; m++) {
        var g = base.map(function (r) { return r.slice(); });
        mapData(g, data, m);
        setupTypeInfo(g, ei, m, false);
        var s = penalty(g);
        allMasks.push(g);
        if (!best || s < best.score) best = { score: s, mod: g, mask: m };
      }
      if (returnAll) return { version: version, masks: allMasks, best: best.mask };
      return best.mod;
    }

    return { matrix: matrix, all: all, versionOf: function (text, eclName) {
      var bytes = utf8(text), ei = ECL_INDEX[eclName] || 1;
      for (var v = 1; v <= 6; v++) {
        var b = blocksOf(RS[v][ei]);
        if (4 + 8 + bytes.length * 8 <= dataCount(b) * 8) return v;
      }
      return 0;
    } };
  })();

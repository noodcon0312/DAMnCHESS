// MIT, Thanks to Caissa

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <ctype.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>
#include <math.h>
#include <stddef.h>
#include <strings.h>
#ifdef SYZYGY
#include "tbprobe.h"
#endif

typedef uint64_t u64;
typedef uint32_t Move;
enum { P, N, B, R, Q, K, NONE };
#define BIT(s) (1ULL << (s))
#define LSB(b) __builtin_ctzll(b)
#define CNT(b) __builtin_popcountll(b)
#define FROM(m) ((m) & 63)
#define TO(m) (((m) >> 6) & 63)
#define PROMO(m) ((m) >> 12)
#define INF 32000
#define MATE 31000
#define MAXPLY 100
#define FILE_A 0x0101010101010101ULL

typedef struct {
    u64 bb[2][6], occ[2], key, pkey, nkey[2];
    int8_t pc[64];
    int side, castle, ep, half;
} Pos;

typedef struct { u64 mask, magic, *tab; int shift; } Magic;
static Magic MR[64], MB[64];
static u64 NA[64], KA[64], PA[2][64], RT[102400], BT[5248];
static u64 ZP[2][6][64], ZC[16], ZE[64], ZS;
static u64 BTW[64][64], LINE[64][64];

static int CROOK[4] = {7, 0, 63, 56};
static uint8_t CMASK[64];
static int chess960;
static inline int is_castle(const Pos *p, Move m) {
    return p->pc[FROM(m)] == K && (p->occ[p->side] & BIT(TO(m)));
}

static u64 rnd(void) {
    static u64 s = 0x9E3779B97F4A7C15ULL;
    s ^= s >> 12; s ^= s << 25; s ^= s >> 27;
    return s * 2685821657736338717ULL;
}

static u64 slide(int sq, u64 occ, int rook) {
    static const int D[2][4][2] = {{{1,1},{1,-1},{-1,1},{-1,-1}}, {{1,0},{-1,0},{0,1},{0,-1}}};
    u64 a = 0;
    for (int i = 0; i < 4; i++)
        for (int f = sq%8 + D[rook][i][0], r = sq/8 + D[rook][i][1]; f >= 0 && f < 8 && r >= 0 && r < 8;
             f += D[rook][i][0], r += D[rook][i][1]) {
            a |= BIT(r*8+f);
            if (occ & BIT(r*8+f)) break;
        }
    return a;
}

static void init_magic(Magic *M, u64 *tab, int rook) {
    static u64 occ[4096], ref[4096];
    static int seen[4096];
    for (int s = 0; s < 64; s++) {
        u64 edge = ((0xFFULL | 0xFFULL << 56) & ~(0xFFULL << (s/8*8))) |
                   ((FILE_A | FILE_A << 7) & ~(FILE_A << (s%8)));
        Magic *m = &M[s];
        m->mask = slide(s, 0, rook) & ~edge;
        m->shift = 64 - CNT(m->mask);
        m->tab = tab;
        int n = 0;
        u64 o = 0;
        do { occ[n] = o; ref[n] = slide(s, o, rook); n++; o = (o - m->mask) & m->mask; } while (o);
        memset(seen, 0, sizeof seen);
        for (int try = 1;; try++) {
            m->magic = rnd() & rnd() & rnd();
            int i = 0;
            for (; i < n; i++) {
                unsigned x = (unsigned)((occ[i] * m->magic) >> m->shift);
                if (seen[x] != try) { seen[x] = try; m->tab[x] = ref[i]; }
                else if (m->tab[x] != ref[i]) break;
            }
            if (i == n) break;
        }
        tab += n;
    }
}

#define SLIDE(M, s, o) (M[s].tab[(((o) & M[s].mask) * M[s].magic) >> M[s].shift])
static inline u64 attacks(int pt, int s, u64 occ) {
    if (pt == N) return NA[s];
    if (pt == K) return KA[s];
    u64 a = 0;
    if (pt == B || pt == Q) a |= SLIDE(MB, s, occ);
    if (pt == R || pt == Q) a |= SLIDE(MR, s, occ);
    return a;
}

static void init(void) {
    static const int kn[8][2] = {{1,2},{2,1},{2,-1},{1,-2},{-1,-2},{-2,-1},{-2,1},{-1,2}};
    for (int s = 0; s < 64; s++) {
        int f = s%8, r = s/8;
        for (int i = 0; i < 8; i++) {
            int x = f+kn[i][0], y = r+kn[i][1];
            if (x >= 0 && x < 8 && y >= 0 && y < 8) NA[s] |= BIT(y*8+x);
        }
        for (int y = r-1; y <= r+1; y++)
            for (int x = f-1; x <= f+1; x++)
                if (x >= 0 && x < 8 && y >= 0 && y < 8 && y*8+x != s) KA[s] |= BIT(y*8+x);
        for (int c = 0; c < 2; c++) {
            int y = r + (c ? -1 : 1);
            if (y < 0 || y > 7) continue;
            if (f > 0) PA[c][s] |= BIT(y*8+f-1);
            if (f < 7) PA[c][s] |= BIT(y*8+f+1);
        }
    }
    init_magic(MR, RT, 1);
    init_magic(MB, BT, 0);
    for (int a = 0; a < 64; a++)
        for (int b = 0; b < 64; b++)
            for (int r = 0; r < 2; r++) {
                if (a == b || !(slide(a, 0, r) & BIT(b))) continue;
                LINE[a][b] = (slide(a, 0, r) & slide(b, 0, r)) | BIT(a) | BIT(b);
                BTW[a][b] = slide(a, BIT(b), r) & slide(b, BIT(a), r);
            }
    for (int c = 0; c < 2; c++)
        for (int p = 0; p < 6; p++)
            for (int s = 0; s < 64; s++) ZP[c][p][s] = rnd();
    for (int i = 0; i < 16; i++) ZC[i] = rnd();
    for (int i = 0; i < 64; i++) ZE[i] = rnd();
    ZS = rnd();
}

static void put(Pos *p, int c, int t, int s) {
    p->bb[c][t] |= BIT(s); p->occ[c] |= BIT(s); p->pc[s] = t; p->key ^= ZP[c][t][s];
    if (t == P) p->pkey ^= ZP[c][t][s]; else p->nkey[c] ^= ZP[c][t][s];
}
static void take(Pos *p, int c, int s) {
    int t = p->pc[s];
    p->bb[c][t] &= ~BIT(s); p->occ[c] &= ~BIT(s); p->pc[s] = NONE; p->key ^= ZP[c][t][s];
    if (t == P) p->pkey ^= ZP[c][t][s]; else p->nkey[c] ^= ZP[c][t][s];
}

static int attacked(const Pos *p, int s, int by) {
    u64 occ = p->occ[0] | p->occ[1];
    const u64 *b = p->bb[by];
    return (PA[!by][s] & b[P]) || (NA[s] & b[N]) || (KA[s] & b[K]) ||
           (SLIDE(MB, s, occ) & (b[B] | b[Q])) || (SLIDE(MR, s, occ) & (b[R] | b[Q]));
}
static int in_check(const Pos *p, int c) { return attacked(p, LSB(p->bb[c][K]), !c); }

static void make(Pos *p, Move m) {
    int us = p->side, f = FROM(m), t = TO(m), pt = p->pc[f], castle = is_castle(p, m), cap = castle ? NONE : p->pc[t];
    p->key ^= ZC[p->castle];
    if (p->ep >= 0) p->key ^= ZE[p->ep];
    p->half = (pt == P || cap != NONE) ? 0 : p->half + 1;
    if (castle) {
        int r = f & 56, kd = r + (t > f ? 6 : 2), rd = r + (t > f ? 5 : 3);
        take(p, us, f); take(p, us, t);
        put(p, us, K, kd); put(p, us, R, rd);
    } else {
        if (cap != NONE) take(p, !us, t);
        if (pt == P && t == p->ep) take(p, !us, t ^ 8);
        take(p, us, f);
        put(p, us, PROMO(m) ? (int)PROMO(m) : pt, t);
    }
    p->ep = -1;
    if (pt == P && (t ^ f) == 16 && (PA[us][(f+t)/2] & p->bb[!us][P])) p->ep = (f+t)/2;
    p->castle &= CMASK[f] & CMASK[t];
    p->key ^= ZC[p->castle] ^ ZS;
    if (p->ep >= 0) p->key ^= ZE[p->ep];
    p->side = !us;
}

static void add(Move *l, int *n, int f, int t, int pawn) {
    if (pawn && (t < 8 || t >= 56))
        for (int pr = Q; pr >= N; pr--) l[(*n)++] = f | t << 6 | pr << 12;
    else l[(*n)++] = f | t << 6;
}

static int can_castle(const Pos *p, int kingside) {
    int us = p->side, idx = us*2 + !kingside;
    if (!(p->castle >> idx & 1)) return 0;
    int rs = CROOK[idx], k = LSB(p->bb[us][K]), r = us ? 56 : 0;
    if (p->pc[rs] != R || !(p->occ[us] & BIT(rs))) return 0;
    int kd = r + (kingside ? 6 : 2), rd = r + (kingside ? 5 : 3);
    u64 path = BTW[k][kd] | BIT(kd) | BTW[rs][rd] | BIT(rd);
    if (((p->occ[0] | p->occ[1]) ^ BIT(k) ^ BIT(rs)) & path) return 0;
    for (u64 x = (BTW[k][kd] | BIT(k)) & ~BIT(kd); x; x &= x-1)
        if (attacked(p, LSB(x), !us)) return 0;
    return 1;
}

enum { GEN_CAP = 1, GEN_QUIET = 2, GEN_ALL = 3 };
static int gen_type(const Pos *p, Move *l, int type) {
    int n = 0, us = p->side, up = us ? -8 : 8;
    u64 occ = p->occ[0] | p->occ[1], x, a;
    u64 mask = (type & GEN_CAP ? p->occ[!us] : 0) | (type & GEN_QUIET ? ~occ : 0);
    for (x = p->bb[us][P]; x; x &= x-1) {
        int f = LSB(x), t = f + up;
        if (!(occ & BIT(t))) {
            if (type & (t < 8 || t >= 56 ? GEN_CAP : GEN_QUIET)) add(l, &n, f, t, 1);
            if ((type & GEN_QUIET) && f/8 == (us ? 6 : 1) && !(occ & BIT(t+up))) add(l, &n, f, t+up, 0);
        }
        if (type & GEN_CAP) {
            a = PA[us][f] & (p->occ[!us] | (p->ep >= 0 ? BIT(p->ep) : 0));
            for (; a; a &= a-1) add(l, &n, f, LSB(a), 1);
        }
    }
    for (int pt = N; pt <= K; pt++)
        for (x = p->bb[us][pt]; x; x &= x-1) {
            int f = LSB(x);
            for (a = attacks(pt, f, occ) & mask; a; a &= a-1) add(l, &n, f, LSB(a), 0);
        }
    if (type & GEN_QUIET) {
        if (can_castle(p, 1)) add(l, &n, LSB(p->bb[us][K]), CROOK[us*2], 0);
        if (can_castle(p, 0)) add(l, &n, LSB(p->bb[us][K]), CROOK[us*2+1], 0);
    }
    return n;
}
static int gen(const Pos *p, Move *l) { return gen_type(p, l, GEN_ALL); }

static int pseudo(const Pos *p, Move m) {
    int f = FROM(m), t = TO(m), pr = PROMO(m), us = p->side, up = us ? -8 : 8;
    if (!(p->occ[us] & BIT(f))) return 0;
    if (p->occ[us] & BIT(t))
        return p->pc[f] == K && !pr && ((t == CROOK[us*2] && can_castle(p, 1)) || (t == CROOK[us*2+1] && can_castle(p, 0)));
    int pt = p->pc[f];
    u64 occ = p->occ[0] | p->occ[1];
    if (pt == P) {
        if (t < 8 || t >= 56 ? pr < N || pr > Q : pr != 0) return 0;
        if (t == f + up) return !(occ & BIT(t));
        if (t == f + 2*up) return f/8 == (us ? 6 : 1) && !(occ & (BIT(f+up) | BIT(t)));
        return (PA[us][f] & BIT(t)) && ((p->occ[!us] & BIT(t)) || t == p->ep);
    }
    if (pr) return 0;
    return (attacks(pt, f, occ) & BIT(t)) != 0;
}

static void from_fen(Pos *p, const char *s) {
    memset(p, 0, sizeof *p);
    memset(p->pc, NONE, sizeof p->pc);
    p->ep = -1;
    int f = 0, r = 7;
    for (; *s && *s != ' '; s++) {
        if (*s == '/') { r--; f = 0; }
        else if (isdigit((unsigned char)*s)) f += *s - '0';
        else {
            const char *q = strchr("pnbrqk", tolower((unsigned char)*s));
            if (q && f < 8 && r >= 0) put(p, islower((unsigned char)*s) != 0, (int)(q - "pnbrqk"), r*8 + f++);
        }
    }
    char side = 'w', cs[5] = "-", ep[3] = "-";
    sscanf(s, " %c %4s %2s %d", &side, cs, ep, &p->half);
    p->side = side == 'b';
    memset(CMASK, 15, sizeof CMASK);
    for (char *q = cs; *q; q++) {
        int c = islower((unsigned char)*q) != 0, base = c ? 56 : 0, ch = toupper((unsigned char)*q), rs = -1;
        if (!p->bb[c][K]) continue;
        int k = LSB(p->bb[c][K]);
        if (k / 8 != base / 8) continue;
        if (ch == 'K') { for (int s = base+7; s > k; s--) if (p->bb[c][R] & BIT(s)) { rs = s; break; } }
        else if (ch == 'Q') { for (int s = base; s < k; s++) if (p->bb[c][R] & BIT(s)) { rs = s; break; } }
        else if (ch >= 'A' && ch <= 'H' && (p->bb[c][R] & BIT(base + ch - 'A'))) rs = base + ch - 'A';
        if (rs < 0) continue;
        int idx = c*2 + (rs < k);
        p->castle |= 1 << idx;
        CROOK[idx] = rs;
        CMASK[rs] &= ~(1 << idx);
        CMASK[k] &= ~(3 << c*2);
    }
    if (ep[0] != '-') p->ep = (ep[1]-'1')*8 + ep[0]-'a';
    p->key ^= ZC[p->castle] ^ (p->side ? ZS : 0) ^ (p->ep >= 0 ? ZE[p->ep] : 0);
}

#define TB_WIN_SCORE 29900
#define TB_BOUND 29500
static const short PSQT[6][64][2] = {
{
 {0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0},
 {98,178},{134,173},{61,158},{95,134},{68,147},{126,132},{34,165},{-11,187},
 {-6,94},{7,100},{26,85},{31,67},{65,56},{56,53},{25,82},{-20,84},
 {-14,32},{13,24},{6,13},{21,5},{23,-2},{12,4},{17,17},{-23,17},
 {-27,13},{-2,9},{-5,-3},{12,-7},{17,-7},{6,-8},{10,3},{-25,-1},
 {-26,4},{-4,7},{-4,-6},{-10,1},{3,0},{3,-5},{33,-1},{-12,-8},
 {-35,13},{-1,8},{-20,8},{-23,10},{-15,13},{24,0},{38,2},{-22,-7},
 {0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0},{0,0}},
{
 {-167,-58},{-89,-38},{-34,-13},{-49,-28},{61,-31},{-97,-27},{-15,-63},{-107,-99},
 {-73,-25},{-41,-8},{72,-25},{36,-2},{23,-9},{62,-25},{7,-24},{-17,-52},
 {-47,-24},{60,-20},{37,10},{65,9},{84,-1},{129,-9},{73,-19},{44,-41},
 {-9,-17},{17,3},{19,22},{53,22},{37,22},{69,11},{18,8},{22,-18},
 {-13,-18},{4,-6},{16,16},{13,25},{28,16},{19,17},{21,4},{-8,-18},
 {-23,-23},{-9,-3},{12,-1},{10,15},{19,10},{17,-3},{25,-20},{-16,-22},
 {-29,-42},{-53,-20},{-12,-10},{-3,-5},{-1,-2},{18,-20},{-14,-23},{-19,-44},
 {-105,-29},{-21,-51},{-58,-23},{-33,-15},{-17,-22},{-28,-18},{-19,-50},{-23,-64}},
{
 {-29,-14},{4,-21},{-82,-11},{-37,-8},{-25,-7},{-42,-9},{7,-17},{-8,-24},
 {-26,-8},{16,-4},{-18,7},{-13,-12},{30,-3},{59,-13},{18,-4},{-47,-14},
 {-16,2},{37,-8},{43,0},{40,-1},{35,-2},{50,6},{37,0},{-2,4},
 {-4,-3},{5,9},{19,12},{50,9},{37,14},{37,10},{7,3},{-2,2},
 {-6,-6},{13,3},{13,13},{26,19},{34,7},{12,10},{10,-3},{4,-9},
 {0,-12},{15,-3},{15,8},{15,10},{14,13},{27,3},{18,-7},{10,-15},
 {4,-14},{15,-18},{16,-7},{0,-1},{7,4},{21,-9},{33,-15},{1,-27},
 {-33,-23},{-3,-9},{-14,-23},{-21,-5},{-13,-9},{-12,-16},{-39,-5},{-21,-17}},
{
 {32,13},{42,10},{32,18},{51,15},{63,12},{9,12},{31,8},{43,5},
 {27,11},{32,13},{58,13},{62,11},{80,-3},{67,3},{26,8},{44,3},
 {-5,7},{19,7},{26,7},{36,5},{17,4},{45,-3},{61,-5},{16,-3},
 {-24,4},{-11,3},{7,13},{26,1},{24,2},{35,1},{-8,-1},{-20,2},
 {-36,3},{-26,5},{-12,8},{-1,4},{9,-5},{-7,-6},{6,-8},{-23,-11},
 {-45,-4},{-25,0},{-16,-5},{-17,-1},{3,-7},{0,-12},{-5,-8},{-33,-16},
 {-44,-6},{-16,-6},{-20,0},{-9,2},{-1,-9},{11,-9},{-6,-11},{-71,-3},
 {-19,-9},{-13,2},{1,3},{17,-1},{16,-5},{7,-13},{-37,4},{-26,-20}},
{
 {-28,-9},{0,22},{29,22},{12,27},{59,27},{44,19},{43,10},{45,20},
 {-24,-17},{-39,20},{-5,32},{1,41},{-16,58},{57,25},{28,30},{54,0},
 {-13,-20},{-17,6},{7,9},{8,49},{29,47},{56,35},{47,19},{57,9},
 {-27,3},{-27,22},{-16,24},{-16,45},{-1,57},{17,40},{-2,57},{1,36},
 {-9,-18},{-26,28},{-9,19},{-10,47},{-2,31},{-4,34},{3,39},{-3,23},
 {-14,-16},{2,-27},{-11,15},{-2,6},{-5,9},{2,17},{14,10},{5,5},
 {-35,-22},{-8,-23},{11,-30},{2,-16},{8,-16},{15,-23},{-3,-36},{1,-32},
 {-1,-33},{-18,-28},{-9,-22},{10,-43},{-15,-5},{-25,-32},{-31,-20},{-50,-41}},
{
 {-65,-74},{23,-35},{16,-18},{-15,-18},{-56,-11},{-34,15},{2,4},{13,-17},
 {29,-12},{-1,17},{-20,14},{-7,17},{-8,17},{-4,38},{-38,23},{-29,11},
 {-9,10},{24,17},{2,23},{-16,15},{-20,20},{6,45},{22,44},{-22,13},
 {-17,-8},{-20,22},{-12,24},{-27,27},{-30,26},{-25,33},{-14,26},{-36,3},
 {-49,-18},{-1,-4},{-27,21},{-39,24},{-46,27},{-44,23},{-33,9},{-51,-11},
 {-14,-19},{-14,-3},{-22,11},{-46,21},{-44,23},{-30,16},{-15,7},{-27,-9},
 {1,-27},{7,-11},{-8,4},{-64,13},{-43,14},{-16,4},{9,-5},{8,-17},
 {-15,-53},{36,-34},{12,-21},{-54,-11},{8,-28},{-28,-14},{24,-24},{14,-43}}};

static const int MG[7] = {82, 337, 365, 477, 1025, 0, 0}, EG[7] = {94, 281, 297, 512, 936, 0, 0};
#define KNOWN_WIN 20000
#define LIGHT 0x55AA55AA55AA55AAULL

enum { OPENING, MIDDLE, ENDING };
static int stage = OPENING;

static int material_phase(const Pos *p) {
    return CNT(p->bb[0][N] | p->bb[1][N] | p->bb[0][B] | p->bb[1][B])
         + 2*CNT(p->bb[0][R] | p->bb[1][R]) + 4*CNT(p->bb[0][Q] | p->bb[1][Q]);
}
static int stage_of(const Pos *p) {
    if (material_phase(p) <= 8) return ENDING;
    return CNT(p->occ[p->side]) == 16 ? OPENING : MIDDLE;
}

static int opening_terms(const Pos *p, int c) {
    u64 occ = p->occ[0] | p->occ[1], cover = 0;
    for (u64 x = p->bb[c][P]; x; x &= x-1) cover |= PA[c][LSB(x)];
    for (int t = N; t <= K; t++)
        for (u64 x = p->bb[c][t]; x; x &= x-1) cover |= attacks(t, LSB(x), occ);
    u64 their_half = c ? 0x00000000FFFFFFFFULL : 0xFFFFFFFF00000000ULL;
    int v = 6 * CNT(cover & 0x0000001818000000ULL)
          + 3 * CNT(cover & their_half)
          + 8 * CNT(cover & p->occ[c] & ~p->bb[c][K]);
    u64 home = c ? 0x6600000000000000ULL : 0x66ULL;
    v -= 30 * CNT((p->bb[c][N] | p->bb[c][B]) & home);
    int k = LSB(p->bb[c][K]), rank = c ? 7 - k/8 : k/8;
    if (rank == 0 && (k%8 <= 2 || k%8 >= 6)) v += 90;
    else if (p->castle >> (c*2) & 3) v += 40;
    return v;
}

static int ending_terms(const Pos *p, int c) {
    static const int PASS[8] = {0, 20, 30, 60, 120, 220, 350, 0};
    int v = 0;
    for (u64 x = p->bb[c][P]; x; x &= x-1) {
        int q = LSB(x), f = q%8, r = q/8;
        u64 files = FILE_A << f;
        if (f) files |= FILE_A << (f-1);
        if (f < 7) files |= FILE_A << (f+1);
        u64 ahead = c ? BIT(r*8) - 1 : ~0ULL << (r*8+8);
        if (!(p->bb[!c][P] & files & ahead)) v += PASS[c ? 7-r : r];
    }
    int mat = 0, emat = 0;
    for (int t = P; t < K; t++) { mat += MG[t]*CNT(p->bb[c][t]); emat += MG[t]*CNT(p->bb[!c][t]); }
    if (mat >= emat + 400) {
        int a = LSB(p->bb[c][K]), b = LSB(p->bb[!c][K]), f = b%8, r = b/8;
        v += 20 * ((f < 4 ? 3-f : f-4) + (r < 4 ? 3-r : r-4));
        v += 10 * (14 - abs(a%8 - f) - abs(a/8 - r));
    }
    return v;
}

static int dist(int a, int b) {
    int x = abs(a%8 - b%8), y = abs(a/8 - b/8);
    return x > y ? x : y;
}
static int edge_dist(int s) {
    int f = s%8 < 4 ? s%8 : 7 - s%8, r = s/8 < 4 ? s/8 : 7 - s/8;
    return f < r ? f : r;
}
static int corner_dist(int s) {
    int a = dist(s, 0), b = dist(s, 7), c = dist(s, 56), d = dist(s, 63);
    if (b < a) a = b;
    if (d < c) c = d;
    return a < c ? a : c;
}
static inline int imax(int a, int b) { return a > b ? a : b; }
static inline int imin(int a, int b) { return a < b ? a : b; }

static int endgame_side(const Pos *p, int s, int *out) {
    int w = !s, x = s ? 56 : 0, n[2][6];
    for (int t = P; t <= Q; t++) { n[0][t] = CNT(p->bb[s][t]); n[1][t] = CNT(p->bb[w][t]); }
    int sn = n[0][N] + n[0][B] + n[0][R] + n[0][Q], wn = n[1][N] + n[1][B] + n[1][R] + n[1][Q];
    int sp = n[0][P], wp = n[1][P];
    if (!sn && !sp) return 0;
    int sk = LSB(p->bb[s][K]) ^ x, wk = LSB(p->bb[w][K]) ^ x;
    int stm_strong = p->side == s, stm_weak = !stm_strong;
    int lone = !wn && !wp;

    if (lone && !sp && (n[0][Q] || n[0][R] || sn >= 3 || (n[0][B] && n[0][N]))
        && !(sn == n[0][B]) && !(sn == n[0][N])) {
        if (stm_weak && !in_check(p, w)) {
            int from = LSB(p->bb[w][K]), moves = 0;
            for (u64 b = KA[from] & ~p->occ[w]; b; b &= b-1) {
                Pos c = *p;
                make(&c, from | LSB(b) << 6);
                if (in_check(&c, w)) continue;
                if ((p->occ[s] & (b & -b)) && CNT(p->occ[0] | p->occ[1]) == 3) { *out = 0; return 1; }
                moves++;
            }
            if (!moves) { *out = 0; return 1; }
        }
        int v = EG[Q]*n[0][Q] + EG[R]*n[0][R] + EG[B]*n[0][B]/4 + EG[N]*n[0][N];
        if (v > 4000) v = 4000 + (v - 4000)/16;
        v += KNOWN_WIN + 256*(3 - edge_dist(wk)) - 8*dist(wk, sk);
        u64 occ = p->occ[0] | p->occ[1];
        for (u64 b = p->bb[s][N]; b; b &= b-1) {
            int q = LSB(b);
            v += imin(4, CNT(NA[q] & ~occ)) - dist(wk, q ^ x);
        }
        for (u64 b = p->bb[s][R]; b; b &= b-1) {
            int mob = CNT(attacks(R, LSB(b), occ) & ~occ);
            v += imin(8, mob) - (mob ? 0 : 512);
        }
        *out = imin(v, TB_BOUND - 1);
        return 1;
    }
    if (!sp && !wp && n[0][N] == sn && !wn) {
        if (sn <= 2) { *out = 0; return 1; }
        int v = KNOWN_WIN + EG[N]*(sn - 2) + 8*(3 - corner_dist(wk)) - dist(wk, sk);
        for (u64 b = p->bb[s][N]; b; b &= b-1) v -= dist(wk, LSB(b) ^ x);
        *out = v;
        return 1;
    }
    if (!sp && !wp && n[0][N] == sn && n[1][N] == wn && sn == 1 && wn == 1) { *out = 0; return 1; }
    if (!sp && !wp && n[0][B] == sn && (!wn || (wn == 1 && n[1][N] == 1))) {
        int both = (p->bb[s][B] & LIGHT) && (p->bb[s][B] & ~LIGHT);
        if (!both) { *out = 0; return 1; }
        if (!wn) { *out = KNOWN_WIN + 64*(sn - 2) + 8*(3 - corner_dist(wk)) + 7 - dist(wk, sk); return 1; }
        return 0;
    }
    if (!sp && !wp && sn == 1 && wn == 1 && n[0][B] == 1 && n[1][B] == 1) { *out = 0; return 1; }

    if (lone && !sn && sp) {
        u64 pawns = p->bb[s][P];
        int lead = 0;
        for (u64 b = pawns; b; b &= b-1) lead = imax(lead, (LSB(b) ^ x)/8);
        if (!(pawns & ~FILE_A) || !(pawns & ~(FILE_A << 7))) {
            int f = (pawns & FILE_A) ? 0 : 7, promo = 56 + f, pawn = lead*8 + f;
            int wd = dist(wk, promo), sd = dist(sk, promo), pd = dist(pawn, promo);
            if (wd <= 1 || (wd < pd + stm_weak && wd + 1 < sd + stm_weak)) { *out = 0; return 1; }
        }
        if (wk/8 + stm_weak < lead) { *out = KNOWN_WIN + sp*EG[P] + 8*lead; return 1; }
        return 0;
    }
    if (n[0][B] && sn == n[0][B] && sp && lone) {
        u64 pawns = p->bb[s][P];
        int rook_a = !(pawns & ~FILE_A), rook_h = !(pawns & ~(FILE_A << 7));
        if (rook_a || rook_h) {
            int promo = rook_a ? 56 : 63;
            u64 color = (LIGHT >> (promo ^ x) & 1) ? LIGHT : ~LIGHT;
            if (!(p->bb[s][B] & color) && dist(wk, promo) <= 1) { *out = 0; return 1; }
        }
        if ((p->bb[s][B] & LIGHT) && (p->bb[s][B] & ~LIGHT)) {
            int v = KNOWN_WIN + (sn - 2)*EG[B] + (sp - 1)*EG[P] + 8*(3 - corner_dist(wk)) + 7 - dist(wk, sk);
            for (u64 b = pawns; b; b &= b-1) v += 2*((LSB(b) ^ x)/8);
            *out = v;
            return 1;
        }
        if (sp == 1 && sn == 1) {
            int pawn = LSB(pawns) ^ x, bishop = LSB(p->bb[s][B]) ^ x, promo = 56 + pawn%8;
            int bl = (p->bb[s][B] & LIGHT) != 0, pl = (int)(LIGHT >> (promo ^ x) & 1);
            if (bl == pl && dist(sk, wk) > 2 && dist(wk, pawn) > 2 + stm_weak && dist(sk, bishop) > 1 &&
                corner_dist(bishop)) {
                *out = KNOWN_WIN + 16*(pawn/8) + dist(wk, pawn) - dist(sk, pawn);
                return 1;
            }
        }
        return 0;
    }
    if (lone && sn == 1 && n[0][N] == 1 && sp == 1) {
        int pawn = LSB(p->bb[s][P]) ^ x, knight = LSB(p->bb[s][N]);
        if ((pawn == 48 || pawn == 55) && dist(pawn, wk) == 1 && (NA[knight] & p->bb[s][P])) { *out = 0; return 1; }
        return 0;
    }
    if (sn == 1 && n[0][Q] == 1 && !sp) {
        if (!wn && wp == 1) {
            int pawn = LSB(p->bb[w][P]) ^ x, v = 7 - dist(wk, sk), rank = pawn/8;
            if (rank >= 3) v += stm_strong && !in_check(p, s) ? KNOWN_WIN : 800;
            else if (rank != 1 || dist(wk, pawn) != 1 || ((FILE_A << 1 | FILE_A << 3 | FILE_A << 4 | FILE_A << 6) & BIT(pawn))) v += 800;
            *out = v;
            return 1;
        }
        if (!wp && wn == 1 && n[1][N] == 1) {
            int queen = LSB(p->bb[s][Q]), knight = LSB(p->bb[w][N]);
            if (stm_weak && (NA[knight] & NA[queen] & NA[LSB(p->bb[s][K])])) { *out = 0; return 1; }
            *out = KNOWN_WIN + (stm_strong ? 100 : -100) - 8*edge_dist(wk) - 2*dist(wk, sk) + dist(wk, knight ^ x);
            return 1;
        }
    }
    if (sn == 1 && n[0][R] == 1 && !sp && !wn && wp == 1 && stm_strong) {
        int pawn = LSB(p->bb[w][P]) ^ x, pr = pawn/8;
        int sr = sk/8, kr = wk/8, d = dist(wk, pawn);
        int win = sr < pr && sk%8 == pawn%8;
        if (pr > 2 && sr < pr && abs(sk%8 - pawn%8) <= 1) win = 1;
        if ((kr + 1 >= pr && pr > 5) || (kr > pr && pr > 4) || (d >= 6 && pr > 1) ||
            (d >= 4 && kr >= pr && pr > 1) || (d >= 3 && kr >= pr && pr > 3)) win = 1;
        if (win) {
            *out = KNOWN_WIN + 300 - 16*pr - dist(pawn, sk) + d;
            return 1;
        }
        return 0;
    }
    if (sn == 1 && n[0][R] == 1 && sp == 1 && wn == 1 && n[1][R] == 1 && !wp) {
        int rook = LSB(p->bb[s][R]) ^ x, pawn = LSB(p->bb[s][P]) ^ x, wr = LSB(p->bb[w][R]) ^ x;
        int f = pawn%8;
        if (f > 0 && f < 7 && pawn/8 >= 6 && sk%8 == f && sk/8 > pawn/8 &&
            ((sk%8 < rook%8 && rook%8 < wk%8) || (sk%8 > rook%8 && rook%8 > wk%8))) {
            *out = KNOWN_WIN;
            return 1;
        }
        if (dist(wk, 56 + f) <= 1 && pawn/8 < 5 && sk/8 < 5 && wr/8 == 5) { *out = 0; return 1; }
    }
    return 0;
}

static int insufficient(const Pos *p) {
    if (p->bb[0][P] | p->bb[1][P] | p->bb[0][R] | p->bb[1][R] | p->bb[0][Q] | p->bb[1][Q]) return 0;
    u64 bishops = p->bb[0][B] | p->bb[1][B], knights = p->bb[0][N] | p->bb[1][N];
    if (!knights) {
        if (CNT(bishops) <= 1) return 1;
        if (CNT(p->bb[0][B]) == 1 && CNT(p->bb[1][B]) == 1) return !(bishops & LIGHT) || !(bishops & ~LIGHT);
    }
    return !bishops && CNT(knights) <= 1;
}

static int eval(const Pos *p) {
    if (insufficient(p)) return 0;
    for (int s = 0; s < 2; s++) {
        int v;
        if (endgame_side(p, s, &v))
            return p->side == s ? v : -v;
    }
    u64 occ = p->occ[0] | p->occ[1], att[2] = {0, 0};
    for (int c = 0; c < 2; c++) {
        for (u64 x = p->bb[c][P]; x; x &= x-1) att[c] |= PA[c][LSB(x)];
        for (int t = N; t <= K; t++)
            for (u64 x = p->bb[c][t]; x; x &= x-1) att[c] |= attacks(t, LSB(x), occ);
    }
    int value = 0, mg = 0, eg = 0;
    for (int c = 0; c < 2; c++) {
        int sg = c ? -1 : 1, flip = c ? 0 : 56, k = LSB(p->bb[c][K]);
        for (int t = P; t <= K; t++)
            for (u64 x = p->bb[c][t]; x; x &= x-1) {
                int s = LSB(x) ^ flip;
                mg += sg * (MG[t] + PSQT[t][s][0]);
                eg += sg * (EG[t] + PSQT[t][s][1]);
            }
        if (!p->bb[c][P]) value -= sg * 120;
        value += sg * 2 * CNT(att[c] & ~p->occ[c]);
        value += sg * 5 * CNT(att[c] & p->occ[c]);
        value += sg * 5 * CNT((u64)(p->castle >> (c*2) & 3));
        value += sg * 3 * CNT(p->occ[c] & KA[k]);
        if (att[c] & p->bb[!c][K]) value += sg * 20;
    }
    if (stage == OPENING) mg += (opening_terms(p, 0) - opening_terms(p, 1)) / 2;
    if (stage == ENDING) {
        int d = (ending_terms(p, 0) - ending_terms(p, 1)) / 2;
        mg += d; eg += d;
    }
    int phase = imin(32, CNT(occ));
    value += (mg * phase + eg * (32 - phase)) / 32;
    return (p->side ? -value : value) + CNT(p->occ[p->side]) - 1;
}

enum { EXACT, LOWER, UPPER };
typedef struct { _Atomic u64 k, d; } Entry;
typedef struct { Entry e[4]; } Bucket;
static Bucket *TT;
static u64 tt_n;
static int tt_gen;
typedef struct { Move m; int score, depth, flag, ev, pv; } TTData;

static void tt_clear(void) { memset(TT, 0, tt_n * sizeof *TT); tt_gen = 0; }
static void tt_resize(int mb) {
    u64 n = 1;
    while (n * 2 * sizeof(Bucket) <= (u64)mb << 20) n *= 2;
    free(TT);
    TT = calloc(n, sizeof *TT);
    if (!TT) { n = 1 << 14; TT = calloc(n, sizeof *TT); }
    tt_n = n;
}
static int tt_get(u64 key, TTData *t) {
    Bucket *b = &TT[key & (tt_n-1)];
    for (int i = 0; i < 4; i++) {
        u64 d = atomic_load_explicit(&b->e[i].d, memory_order_relaxed);
        if ((atomic_load_explicit(&b->e[i].k, memory_order_relaxed) ^ d) != key) continue;
        t->m = d & 0x7FFF; t->pv = (d >> 15) & 1; t->score = (int16_t)(d >> 16); t->depth = (uint8_t)(d >> 32);
        t->flag = (d >> 40) & 3; t->ev = (int16_t)(d >> 48);
        return 1;
    }
    return 0;
}
static void tt_put(u64 key, Move m, int score, int depth, int flag, int ev, int pv) {
    // replacement policy follows Caissa's TranspositionTable::Write (MIT)
    Bucket *b = &TT[key & (tt_n-1)];
    Entry *rep = &b->e[0];
    u64 old = 0;
    int same = 0, lowest = 1 << 30;
    for (int i = 0; i < 4; i++) {
        Entry *e = &b->e[i];
        u64 d = atomic_load_explicit(&e->d, memory_order_relaxed);
        same = (atomic_load_explicit(&e->k, memory_order_relaxed) ^ d) == key;
        if (same || !d) { rep = e; old = d; break; }
        int age = (64 + tt_gen - (int)((d >> 42) & 63)) & 63;
        int relevance = (int)(uint8_t)(d >> 32) - age;
        if (relevance < lowest) { lowest = relevance; rep = e; }
    }
    if (same) {
        if (flag != EXACT && depth < (int)(uint8_t)(old >> 32) - 4 && (int)((old >> 42) & 63) == (tt_gen & 63)) {
            if ((old & 0x7FFF) || !m) return;
            u64 d = old | (u64)(m & 0x7FFF);
            atomic_store_explicit(&rep->d, d, memory_order_relaxed);
            atomic_store_explicit(&rep->k, key ^ d, memory_order_relaxed);
            return;
        }
        if (!m) m = old & 0x7FFF;
    }
    u64 d = (u64)(m & 0x7FFF) | (u64)(pv != 0) << 15 | (u64)(uint16_t)score << 16 | (u64)(uint8_t)depth << 32 |
            (u64)flag << 40 | (u64)(tt_gen & 63) << 42 | (u64)(uint16_t)ev << 48;
    atomic_store_explicit(&rep->d, d, memory_order_relaxed);
    atomic_store_explicit(&rep->k, key ^ d, memory_order_relaxed);
}

#define NOEV 32001
typedef struct { Move pv[MAXPLY + 4]; Move move; int len, score; } Line;
typedef struct {
    u64 keys[1024 + MAXPLY + 8];
    _Atomic u64 nodes;
    int nkeys, root_n, id, done_depth, score, seldepth, nex, root_depth;
    u64 root_total, root_best_nodes;
    Move killer[MAXPLY + 4], best, rootbest, roothint;
    Move rootex[256];
    Move pv[MAXPLY + 4][MAXPLY + 4];
    int pvlen[MAXPLY + 4];
    Line lines[256], tmp[256];
    Pos root;
    pthread_t th;
    int sev[MAXPLY + 4], stk[MAXPLY + 4], cutoffs[MAXPLY + 4];
    Move excl[MAXPLY + 4];
    Move mv[MAXPLY + 4];
    int16_t qhist[2][2][2][4096], phist[512][768], caph[2][6][6][64], cont[768][768];
    int16_t pcorr[2][16384], ncorr[2][2][16384], ccorr[2][768][768];
    Move counter[2][768];
} Thread;

static atomic_int stop_flag, user_stop, pondering;
static _Atomic long long t_hard, t_soft, t_end, t_base;
static long long d_soft, d_hard, d_end;
static int max_depth, nthreads = 1, multipv = 1, infinite;
static int use_genius = 1, genius_margin = 0;
static int RED_Q[64][64], RED_C[64][64];
static Thread *T;

static u64 max_nodes;
static int mate_limit;
static Move smoves[256];
static int nsm, tb_root_score = 32001;
static int move_overhead = 30, analyse, eval_random;
static u64 random_seed;
static int tb_probe_depth = 1, tb_probe_limit = 7, tb_rule50 = 1;
static _Atomic u64 tbhits;
static long long t_start;

static u64 total_nodes(void) {
    u64 n = 0;
    for (int i = 0; i < nthreads; i++) n += atomic_load_explicit(&T[i].nodes, memory_order_relaxed);
    return n;
}
static int in_smoves(Move m) {
    for (int i = 0; i < nsm; i++) if (smoves[i] == m) return 1;
    return 0;
}
static void name(const Pos *p, Move m, char *o) {
    int f = FROM(m), t = TO(m);
    if (!chess960 && is_castle(p, m)) t = (f & 56) + (t > f ? 6 : 2);
    sprintf(o, "%c%d%c%d", 'a'+f%8, f/8+1, 'a'+t%8, t/8+1);
    if (PROMO(m)) sprintf(o+4, "%c", "pnbrqk"[PROMO(m)]);
}
#ifdef SYZYGY
static int tb_max_pieces(void) { return tb_probe_limit < (int)TB_LARGEST ? tb_probe_limit : (int)TB_LARGEST; }
#define TB_ARGS(p) (p)->occ[0], (p)->occ[1], (p)->bb[0][K] | (p)->bb[1][K], (p)->bb[0][Q] | (p)->bb[1][Q], \
    (p)->bb[0][R] | (p)->bb[1][R], (p)->bb[0][B] | (p)->bb[1][B], (p)->bb[0][N] | (p)->bb[1][N], (p)->bb[0][P] | (p)->bb[1][P]
#endif

static long long now_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000LL + t.tv_nsec / 1000000;
}

static inline int pidx(const Pos *p, Move m) { return ((p->side*6 + p->pc[FROM(m)]) << 6) | TO(m); }
static inline int is_ep(const Pos *p, Move m) { return p->pc[FROM(m)] == P && (int)TO(m) == p->ep; }
static inline int is_capture(const Pos *p, Move m) { return (p->pc[TO(m)] != NONE && !is_castle(p, m)) || is_ep(p, m); }
static inline int victim(const Pos *p, Move m) { return is_ep(p, m) ? P : p->pc[TO(m)]; }

static const int SEE_VALUE[7] = {97, 491, 514, 609, 1374, 0, 0};

static u64 attackers_to(const Pos *p, int s, u64 occ) {
    return (PA[1][s] & p->bb[0][P]) | (PA[0][s] & p->bb[1][P]) |
           (NA[s] & (p->bb[0][N] | p->bb[1][N])) | (KA[s] & (p->bb[0][K] | p->bb[1][K])) |
           (SLIDE(MB, s, occ) & (p->bb[0][B] | p->bb[1][B] | p->bb[0][Q] | p->bb[1][Q])) |
           (SLIDE(MR, s, occ) & (p->bb[0][R] | p->bb[1][R] | p->bb[0][Q] | p->bb[1][Q]));
}

static int see_ge(const Pos *p, Move m, int th) {
    if (is_castle(p, m)) return 0 >= th;
    int f = FROM(m), t = TO(m), balance = -th;
    if (is_capture(p, m)) balance += SEE_VALUE[victim(p, m)];
    if (balance < 0) return 0;
    balance = SEE_VALUE[p->pc[f]] - balance;
    if (balance <= 0) return 1;

    u64 occ = ((p->occ[0] | p->occ[1]) & ~BIT(f)) | BIT(t);
    u64 all = attackers_to(p, t, occ);
    u64 diag = p->bb[0][B] | p->bb[1][B] | p->bb[0][Q] | p->bb[1][Q];
    u64 line = p->bb[0][R] | p->bb[1][R] | p->bb[0][Q] | p->bb[1][Q];
    u64 pinned[2] = {0, 0}, pinners[2] = {0, 0};
    for (int c = 0; c < 2; c++) {
        int k = LSB(p->bb[c][K]);
        u64 sliders = occ & ~BIT(t) &
            ((SLIDE(MR, k, 0) & (p->bb[!c][R] | p->bb[!c][Q])) | (SLIDE(MB, k, 0) & (p->bb[!c][B] | p->bb[!c][Q])));
        for (; sliders; sliders &= sliders-1) {
            int s = LSB(sliders);
            u64 block = BTW[k][s] & occ;
            if ((block & p->occ[c]) && !(block & (block-1))) { pinned[c] |= block; pinners[c] |= BIT(s); }
        }
    }
    int stm = p->side, result = 1;
    for (;;) {
        stm ^= 1;
        all &= occ;
        u64 ours = all & p->occ[stm], theirs = all & p->occ[!stm];
        if (pinners[stm] & occ) ours &= ~pinned[stm];
        if (!ours) break;
        result ^= 1;
        int piece;
        for (piece = P; piece < K; piece++) if (p->bb[stm][piece] & ours) break;
        if (piece == K) { if (theirs) result ^= 1; break; }
        balance = SEE_VALUE[piece] - balance;
        if (balance < result) break;
        u64 b = p->bb[stm][piece] & ours;
        occ ^= b & -b;
        if (piece == P || piece == B || piece == Q) all |= SLIDE(MB, t, occ) & diag;
        if (piece == R || piece == Q) all |= SLIDE(MR, t, occ) & line;
    }
    return result;
}

#define WINNING_CAPTURE 20000000
#define GOOD_CAPTURE 10000000
#define KILLER_BONUS 1000000
#define COUNTER_BONUS 999999

static inline int to_tt(int s, int ply) { return s > TB_BOUND ? s+ply : s < -TB_BOUND ? s-ply : s; }
static inline int from_tt(int s, int ply) { return s > TB_BOUND ? s-ply : s < -TB_BOUND ? s+ply : s; }

static int tick(Thread *th) {
    u64 n = atomic_load_explicit(&th->nodes, memory_order_relaxed) + 1;
    atomic_store_explicit(&th->nodes, n, memory_order_relaxed);
    if (max_nodes && (th->id || th->done_depth) &&
        (nthreads == 1 ? n >= max_nodes : (n & 255) == 0 && total_nodes() >= max_nodes)) atomic_store(&stop_flag, 1);
    if ((n & 1023) == 0 && t_hard && (th->id || th->done_depth) && now_ms() >= t_hard)
        atomic_store(&stop_flag, 1);
    return atomic_load_explicit(&stop_flag, memory_order_relaxed);
}
static inline int stopped(void) { return atomic_load_explicit(&stop_flag, memory_order_relaxed); }

static int is_draw(const Thread *th, const Pos *p, int check) {
    int seen = 0;
    for (int i = th->nkeys - 2; i >= 0 && i >= th->nkeys - p->half; i -= 2)
        if (th->keys[i] == p->key && (i > th->root_n || ++seen == 2)) return 1;
    return (p->half >= 100 && !check) || insufficient(p);
}

static inline void bump(int16_t *e, int delta) {
    if (delta > 16000) delta = 16000;
    if (delta < -16000) delta = -16000;
    *e += delta - *e * abs(delta) / 16384;
}

static const int CONT_BACK[5] = {1, 2, 3, 4, 6};

static void update_cont(Thread *th, int ply, int idx, int bonus) {
    static const int W[5] = {1024, 1014, 300, 978, 978};
    for (int i = 0; i < 5; i++) {
        int at = ply - CONT_BACK[i];
        if (at >= 0 && th->stk[at] >= 0) bump(&th->cont[th->stk[at]][idx], bonus * W[i] / 1024);
    }
}
static inline int cont_at(const Thread *th, int ply, int back, int idx) {
    return ply >= back && th->stk[ply-back] >= 0 ? th->cont[th->stk[ply-back]][idx] : 0;
}
static inline int16_t *quiet_entry(Thread *th, const Pos *p, Move m) {
    return &th->qhist[p->side][attacked(p, FROM(m), !p->side)][attacked(p, TO(m), !p->side)][m & 4095];
}
static int stat_score(Thread *th, const Pos *p, Move m, int ply) {
    int idx = pidx(p, m);
    return *quiet_entry(th, p, m) + cont_at(th, ply, 1, idx) + cont_at(th, ply, 2, idx) + cont_at(th, ply, 4, idx);
}
static Move counter_move(const Thread *th, const Pos *p, int ply) {
    if (!ply || th->stk[ply-1] < 0) return 0;
    return th->counter[p->side][th->stk[ply-1]];
}

static int pawn_attacked(const Pos *p, int s, int by) { return (PA[!by][s] & p->bb[by][P]) != 0; }
static int minor_attacked(const Pos *p, int s, int by) {
    return pawn_attacked(p, s, by) || (NA[s] & p->bb[by][N]) ||
           (SLIDE(MB, s, p->occ[0] | p->occ[1]) & p->bb[by][B]);
}

static int order_score(Thread *th, const Pos *p, Move m, int ply, Move cm) {
    static const int PROMOTION[5] = {0, -10000000, -10000001, -10000002, 5000000};
    int us = p->side, them = !us, f = FROM(m), t = TO(m), pt = p->pc[f], score = 0;
    if (is_capture(p, m)) {
        int v = victim(p, m);
        if (pt < v) score = WINNING_CAPTURE;
        else if (pt == v || see_ge(p, m, 0)) score = GOOD_CAPTURE;
        else score = -32768;
        score += 4096 * (v + 1) + th->caph[us][pt][v][t] + 32768;
    } else {
        int idx = pidx(p, m);
        score = *quiet_entry(th, p, m) + th->phist[p->pkey % 512][idx]
              + cont_at(th, ply, 1, idx) + cont_at(th, ply, 2, idx) * 1019 / 1024
              + cont_at(th, ply, 4, idx) * 555 / 1024 + cont_at(th, ply, 6, idx) * 582 / 1024;
        if (pt == N || pt == B) {
            if (pawn_attacked(p, f, them)) score += 4000;
            if (pawn_attacked(p, t, them)) score -= 4000;
        } else if (pt == R) {
            if (minor_attacked(p, f, them)) score += 8000;
            if (minor_attacked(p, t, them)) score -= 8000;
        } else if (pt == Q) {
            u64 occ = p->occ[0] | p->occ[1];
            if (minor_attacked(p, f, them) || (SLIDE(MR, f, occ) & p->bb[them][R])) score += 12000;
            if (minor_attacked(p, t, them) || (SLIDE(MR, t, occ) & p->bb[them][R])) score -= 12000;
        }
        if (!PROMO(m)) {
            if (m == th->killer[ply]) score += KILLER_BONUS;
            else if (m == cm) score += COUNTER_BONUS;
        }
    }
    if (PROMO(m)) score += PROMOTION[PROMO(m)];
    return score;
}

typedef struct { Move hint, l[256]; int sc[256], stage, i, n, ply, noisy_only; Move cm; } Picker;

static void picker_init(Picker *mp, const Pos *p, Move hint, int ply, Move cm, int noisy_only) {
    mp->hint = pseudo(p, hint) ? hint : 0;
    mp->stage = 0; mp->ply = ply; mp->cm = cm; mp->noisy_only = noisy_only;
}
static Move picker_next(Picker *mp, Thread *th, const Pos *p, int *score) {
    if (mp->stage == 0) {
        mp->stage = 1;
        if (mp->hint && (!mp->noisy_only || is_capture(p, mp->hint) || PROMO(mp->hint))) {
            *score = WINNING_CAPTURE * 2;
            return mp->hint;
        }
    }
    if (mp->stage == 1) {
        mp->stage = 2;
        mp->n = gen_type(p, mp->l, mp->noisy_only ? GEN_CAP : GEN_ALL);
        for (int i = 0; i < mp->n; i++)
            mp->sc[i] = mp->l[i] == mp->hint ? 0 : order_score(th, p, mp->l[i], mp->ply, mp->cm);
        mp->i = 0;
    }
    while (mp->i < mp->n) {
        int bi = mp->i;
        for (int j = bi+1; j < mp->n; j++) if (mp->sc[j] > mp->sc[bi]) bi = j;
        Move m = mp->l[bi]; int s = mp->sc[bi];
        mp->l[bi] = mp->l[mp->i]; mp->sc[bi] = mp->sc[mp->i]; mp->i++;
        if (m == mp->hint) continue;
        *score = s;
        return m;
    }
    return 0;
}

static void update_pv(Thread *th, int ply, Move m) {
    int n = ply + 1 <= MAXPLY ? th->pvlen[ply+1] : 0;
    if (n > MAXPLY - 1) n = MAXPLY - 1;
    th->pv[ply][0] = m;
    memcpy(th->pv[ply] + 1, th->pv[ply+1], n * sizeof(Move));
    th->pvlen[ply] = n + 1;
}

#define CORR_N 16384
static int16_t *cont_corr(Thread *th, const Pos *p, int ply, int back) {
    if (ply < back + 1 || th->stk[ply-1] < 0 || th->stk[ply-back] < 0) return NULL;
    return &th->ccorr[p->side][th->stk[ply-1]][th->stk[ply-back]];
}
static int adjust_eval(Thread *th, const Pos *p, int ply, int sev) {
    int us = p->side;
    int corr = 53 * th->pcorr[us][p->pkey % CORR_N]
             + 65 * th->ncorr[us][0][p->nkey[0] % CORR_N]
             + 65 * th->ncorr[us][1][p->nkey[1] % CORR_N];
    int16_t *c;
    if ((c = cont_corr(th, p, ply, 2))) corr += 76 * *c;
    if ((c = cont_corr(th, p, ply, 4))) corr += 76 * *c;
    int v = sev + corr / 512;
    v = v * (234 - p->half) / 234;
    if (eval_random) v += (int)(((u64)p->key ^ random_seed) % (2 * eval_random + 1)) - eval_random;
    return v > KNOWN_WIN * 14/10 ? KNOWN_WIN * 14/10 : v < -KNOWN_WIN * 14/10 ? -KNOWN_WIN * 14/10 : v;
}
static void add_corr(int16_t *h, int v) { *h = (int16_t)(*h + v - *h * abs(v) / 1024); }

static inline int has_pieces(const Pos *p) { return (p->occ[p->side] & ~(p->bb[p->side][P] | p->bb[p->side][K])) != 0; }

static int qsearch(Thread *th, const Pos *p, int ply, int alpha, int beta) {
    th->pvlen[ply] = 0;
    if (tick(th)) return 0;
    int check = in_check(p, p->side), pv = beta - alpha > 1, us = p->side;
    if (is_draw(th, p, check)) return 0;
    if (pv && ply > th->seldepth) th->seldepth = ply;

    TTData tt = {0, 0, 0, 0, NOEV, 0};
    int hit = tt_get(p->key, &tt), tts = hit ? from_tt(tt.score, ply) : 0;
    if (hit && !pv && p->half < 80 &&
        (tt.flag == EXACT || (tt.flag == UPPER && tts <= alpha) || (tt.flag == LOWER && tts >= beta))) return tts;

    int best = -INF, sev = NOEV, futility = -INF;
    if (!check) {
        sev = hit && tt.ev != NOEV ? tt.ev : eval(p);
        if (!hit) tt_put(p->key, 0, -INF, 0, LOWER, sev, 0);
        int adj = adjust_eval(th, p, ply, sev);
        best = adj;
        if (hit && abs(tts) < KNOWN_WIN &&
            (tt.flag == EXACT || (tt.flag == LOWER && tts > adj) || (tt.flag == UPPER && tts < adj))) best = tts;
        if (best >= beta) return (best * (1024 - 519) + beta * 519) / 1024;
        if (best > alpha) alpha = best;
        futility = best + 77;
    }
    if (ply >= MAXPLY) return check ? 0 : best;

    Picker mp;
    picker_init(&mp, p, hit ? tt.m : 0, ply, 0, !check);
    Move m, bm = 0, caps[8];
    int score, legal = 0, nc = 0, prev_to = ply && th->mv[ply-1] ? (int)TO(th->mv[ply-1]) : -1;
    while ((m = picker_next(&mp, th, p, &score))) {
        if (best > -TB_BOUND && legal > 3) break;
        int cap = is_capture(p, m);
        if (!check && !cap && PROMO(m) != Q) continue;
        if (best > -TB_BOUND && has_pieces(p)) {
            if (PROMO(m) && PROMO(m) != Q) continue;
            if (cap && futility > -KNOWN_WIN && futility <= alpha && (int)TO(m) != prev_to && !see_ge(p, m, 1)) {
                if (futility > best) best = futility;
                continue;
            }
            if (score < GOOD_CAPTURE && !see_ge(p, m, 0)) break;
        }
        Pos c = *p;
        make(&c, m);
        if (in_check(&c, us)) continue;
        legal++;
        th->keys[th->nkeys++] = p->key;
        th->stk[ply] = pidx(p, m);
        th->mv[ply] = m;
        int s = -qsearch(th, &c, ply+1, -beta, -alpha);
        th->nkeys--;
        if (stopped()) return 0;
        if (cap && nc < 8) caps[nc++] = m;
        if (s > best) {
            best = s;
            if (s > alpha) {
                alpha = s; bm = m;
                if (pv) update_pv(th, ply, m);
                if (s >= beta) {
                    if (cap) {
                        bump(&th->caph[us][p->pc[FROM(m)]][victim(p, m)][TO(m)], 27);
                        for (int i = 0; i < nc; i++)
                            if (caps[i] != m) bump(&th->caph[us][p->pc[FROM(caps[i])]][victim(p, caps[i])][TO(caps[i])], -28);
                    }
                    break;
                }
                if (check) break;
            }
        }
    }
    if (check && !legal) return -MATE + ply;
    if (abs(best) < KNOWN_WIN && best > beta) best = (best * (1024 - 540) + beta * 540) / 1024;
    tt_put(p->key, bm, to_tt(best, ply), 0, best >= beta ? LOWER : UPPER, sev, 0);
    return best;
}

static int search(Thread *th, const Pos *p, int depth, int ply, int alpha, int beta, int cut) {
    if (depth <= 0) return qsearch(th, p, ply, alpha, beta);
    th->pvlen[ply] = 0;
    if (tick(th)) return 0;
    int check = in_check(p, p->side), root_node = !ply, us = p->side;
    int pv = beta - alpha > 1;
    if (!root_node) {
        if (is_draw(th, p, check)) return 0;
        if (alpha < -MATE + ply) alpha = -MATE + ply;
        if (beta > MATE - ply - 1) beta = MATE - ply - 1;
        if (alpha >= beta) return alpha;
    }
    int old_alpha = alpha;
    if (pv && ply > th->seldepth) th->seldepth = ply;
    th->killer[ply+1] = 0;

    Move excluded = th->excl[ply];
    u64 key = p->key;
    TTData tt = {0, 0, 0, 0, NOEV, 0};
    int hit = !excluded && tt_get(key, &tt), tts = hit ? from_tt(tt.score, ply) : 0;
    if (hit && !pv && tt.depth >= depth + (tts >= beta && tts < beta + 80) && p->half < 80 &&
        (tt.flag == EXACT || (tt.flag == UPPER && tts <= alpha) || (tt.flag == LOWER && tts >= beta))) return tts;

    int tb_min = -INF, tb_max = INF;
#ifdef SYZYGY
    if (!root_node && !excluded && TB_LARGEST && !p->half && !p->castle) {
        int n = CNT(p->occ[0] | p->occ[1]), lim = tb_max_pieces();
        if (n <= lim && (n < lim || depth >= tb_probe_depth)) {
            unsigned w = tb_probe_wdl(TB_ARGS(p), 0, 0, p->ep < 0 ? 0 : p->ep, !us);
            if (w != TB_RESULT_FAILED) {
                atomic_fetch_add_explicit(&tbhits, 1, memory_order_relaxed);
                int v = (int)w - 2, dr = tb_rule50;
                int val = v < -dr ? -TB_WIN_SCORE + ply : v > dr ? TB_WIN_SCORE - ply : 2 * v * dr;
                int flag = v < -dr ? UPPER : v > dr ? LOWER : EXACT;
                if (flag == EXACT || (flag == LOWER ? val >= beta : val <= alpha)) {
                    tt_put(key, 0, to_tt(val, ply), depth + 6 < MAXPLY ? depth + 6 : MAXPLY - 1, flag, NOEV, pv);
                    return val;
                }
                if (pv) {
                    if (flag == LOWER) { tb_min = val; if (val > alpha) alpha = val; }
                    else tb_max = val;
                }
            }
        }
    }
#endif

    int sev = NOEV, corrected = NOEV, ev = NOEV;
    if (!check) {
        if (excluded) sev = th->sev[ply];
        else if (hit && tt.ev != NOEV) sev = tt.ev;
        else {
            sev = eval(p);
            tt_put(key, 0, -INF, 0, LOWER, sev, 0);
        }
        corrected = ev = adjust_eval(th, p, ply, sev);
        if (hit && abs(tts) < KNOWN_WIN &&
            (tt.flag == EXACT || (tt.flag == LOWER && tts > ev) || (tt.flag == UPPER && tts < ev))) ev = tts;
    }
    th->sev[ply] = sev;
    if (ply >= MAXPLY) return check ? 0 : ev;

    if (!excluded && depth >= 3 && (cut || (pv && !root_node)) && (!tt.m || tt.depth + 4 < depth)) depth--;

    int null_here = ply && !th->mv[ply-1];
    int improving = 0, opp_worsening = 0;
    if (!check && !null_here) {
        if (ply > 1 && th->sev[ply-2] != NOEV) improving = sev > th->sev[ply-2];
        else if (ply > 3 && th->sev[ply-4] != NOEV) improving = sev > th->sev[ply-4];
    }
    if (!check && ply && th->sev[ply-1] != NOEV) opp_worsening = sev + th->sev[ply-1] > 75;
    th->cutoffs[ply+2] = 0;

    if (!pv && !excluded && !check) {
        int margin = 83 * depth - 145 * improving - 32 * opp_worsening - 26 * depth * !hit;
        if (depth <= 6 && ev <= KNOWN_WIN && ev >= beta + (margin > 16 ? margin : 16))
            return (ev * (1024 - 525) + beta * 525) / 1024;

        if (depth <= 4 && beta < 1200 && ev + 22 + 158 * depth < beta) {
            int q = qsearch(th, p, ply, alpha, beta);
            if (q < beta) return q;
        }

        int nmp_margin = (depth < 4 ? 16 : 0) - (th->cutoffs[ply+1] < 2 ? 19 : 0);
        if (cut && ev >= beta + nmp_margin && sev >= beta && depth >= 3 && has_pieces(p) && ply && !null_here) {
            int r = 3 + depth / 3 + imin(3, (ev - beta) / 85) + improving;
            Pos c = *p;
            if (c.ep >= 0) c.key ^= ZE[c.ep];
            c.ep = -1; c.side ^= 1; c.key ^= ZS; c.half = 0;
            th->keys[th->nkeys++] = p->key;
            th->stk[ply] = -1;
            th->mv[ply] = 0;
            int s = -search(th, &c, depth - r, ply+1, -beta, -beta+1, 0);
            th->nkeys--;
            if (stopped()) return 0;
            if (s >= beta) {
                if (s >= TB_BOUND) s = beta;
                if (abs(beta) < KNOWN_WIN && depth < 10) return s;
                depth -= 5;
                if (depth <= 0) return qsearch(th, p, ply, alpha, beta);
            }
        }

        int pb = beta + 133;
        if (depth >= 5 && abs(beta) < TB_BOUND && !(hit && tt.depth >= depth - 3 && tts < pb)) {
            Picker pc;
            picker_init(&pc, p, hit && tt.m && pseudo(p, tt.m) && is_capture(p, tt.m) ? tt.m : 0, ply, 0, 1);
            Move m;
            int score, threshold = pb - sev;
            while ((m = picker_next(&pc, th, p, &score))) {
                if (score < GOOD_CAPTURE && threshold >= 0) continue;
                if (!see_ge(p, m, threshold)) continue;
                Pos c = *p;
                make(&c, m);
                if (in_check(&c, us)) continue;
                th->keys[th->nkeys++] = p->key;
                th->stk[ply] = pidx(p, m);
                th->mv[ply] = m;
                int s = -qsearch(th, &c, ply+1, -pb, -pb+1);
                if (s >= pb) s = -search(th, &c, depth - 4, ply+1, -pb, -pb+1, !cut);
                th->nkeys--;
                if (stopped()) return 0;
                if (s >= pb) {
                    tt_put(key, m, to_tt(s, ply), depth - 3, LOWER, sev, 0);
                    return s;
                }
            }
        }
    }

    if (!check && sev >= beta) improving = 1;

    Move tt_move = !ply && th->roothint ? th->roothint : hit && pseudo(p, tt.m) ? tt.m : 0;
    int tt_capture = tt_move && (is_capture(p, tt_move) || PROMO(tt_move));
    int tt_recapture = tt_capture && ply && th->mv[ply-1] && TO(tt_move) == TO(th->mv[ply-1]);

    if (!pv && tt_capture && check && hit && tt.flag != UPPER && tt.depth >= depth - 4 &&
        tts >= beta + 329 && abs(tts) < KNOWN_WIN && abs(beta) < KNOWN_WIN) return beta + 329;

    Move cm = counter_move(th, p, ply), m, bm = 0, quiets[32], caps[32];
    int best = -INF, score, move_index = 0, quiet_index = 0, nq = 0, nc = 0;
    int skip_quiets = 0, filtered = 0;
    Picker mp;
    picker_init(&mp, p, tt_move, ply, cm, 0);

    while ((m = picker_next(&mp, th, p, &score))) {
        if (m == excluded) { filtered = 1; continue; }
        if (root_node) {
            int i = 0;
            while (i < th->nex && th->rootex[i] != m) i++;
            if (i < th->nex || (nsm && !in_smoves(m))) { filtered = 1; continue; }
        }
        int cap = is_capture(p, m), quiet = !cap && !PROMO(m), idx = pidx(p, m);
        int under = PROMO(m) && PROMO(m) != Q;
        if (skip_quiets && quiet && score < COUNTER_BONUS - 100000) continue;
        int stat = 0;
        if (quiet) { stat = stat_score(th, p, m, ply); quiet_index++; }

        if (!root_node && best > -KNOWN_WIN) {
            int lmr_depth = depth;
            if (quiet && move_index >= 1)
                lmr_depth = imax(1, depth - (RED_Q[imin(depth, 63)][imin(move_index + 1, 63)] + 512) / 1024);
            if (quiet || under) {
                int d = depth + 2 * pv;
                if (quiet_index >= 4 + (improving ? d * d : d * d / 2)) { skip_quiets = 1; continue; }
                if (quiet_index > 1 && depth < 9 && stat < -234 * lmr_depth - 148 * lmr_depth * lmr_depth) continue;
                if (!check && corrected + 32 * lmr_depth * lmr_depth + stat / 383 < alpha) {
                    skip_quiets = 1;
                    if (quiet_index > 1) continue;
                }
            }
            if (attacked(p, TO(m), !us)) {
                if (cap) {
                    if (depth <= 5 && score < GOOD_CAPTURE && !see_ge(p, m, -120 * depth)) continue;
                } else if (depth <= 9 && !see_ge(p, m, -49 * lmr_depth - stat / 134)) continue;
            }
        }

        int ext = 0;
        if (!root_node) {
            if (!excluded && m == tt_move && hit && depth >= 3 && abs(tts) < KNOWN_WIN &&
                tt.flag != UPPER && tt.depth >= depth - 3) {
                int margin = tt.flag == EXACT ? (depth * 48 + 127) / 128 : depth;
                int sb = imax(-MATE, tts - margin);
                int sd = imax(1, (59 * depth - 215) / 128);
                th->excl[ply] = m;
                int s = search(th, p, sd, ply, sb - 1, sb, 0);
                th->excl[ply] = 0;
                th->sev[ply] = sev;
                th->pvlen[ply] = 0;
                if (stopped()) return 0;
                if (s < sb) {
                    if (ply < 2 * th->root_depth)
                        ext = 1 + (s < sb - 14 - 256 * pv) + (s < sb - 51 - 256 * pv);
                }
                else if (s >= beta) return (s * sd + beta) / (sd + 1);
                else if (tts >= beta) ext = -2 - !pv;
                else if (cut) ext = -2;
                else if (tts <= alpha) ext = -1;
            }
            else if (pv && m == tt_move && tt_recapture) ext = 1;
        }

        Pos c = *p;
        make(&c, m);
        if (in_check(&c, us)) continue;
        move_index++;
        if (root_node && !th->id && now_ms() - t_start > 3000) {
            char mv[8];
            name(p, m, mv);
            printf("info depth %d currmove %s currmovenumber %d\n", th->root_depth, mv, move_index + th->nex);
        }
        u64 nodes_before = atomic_load_explicit(&th->nodes, memory_order_relaxed);
        int gives = in_check(&c, c.side);

        th->keys[th->nkeys++] = p->key;
        th->stk[ply] = idx;
        th->mv[ply] = m;

        int r = 0;
        if (move_index > 1 && (!pv || quiet)) {
            if (quiet) {
                r = RED_Q[imin(depth, 63)][imin(move_index, 63)];
                if (!pv) r += 240;
                if (tt_capture) r += 1168;
                if (score >= COUNTER_BONUS - 100000) r -= 2688;
                r -= (stat + 6877) / 15;
                if (cut) r += 2928;
                if (!improving) r += 608;
                if (gives) r -= 1136;
            } else {
                r = RED_C[imin(depth, 63)][imin(move_index, 63)];
                if (score > WINNING_CAPTURE) r -= 1008;
                if (score < GOOD_CAPTURE) r -= 192;
                if (cut) r += 1296;
                if (!improving) r -= 288;
                if (gives) r += 64;
            }
            if (pv) r -= 1024 * depth / (1 + ply + depth);
            if (hit && tt.depth >= depth) r -= 208;
            r = (r + 512) / 1024;
        }
        int nd = depth + ext - 1;
        if (r > nd) r = nd;
        if (r < 0) r = 0;

        int s = -INF, full = !(pv && move_index == 1);
        if (r > 0) {
            int lmr_depth = nd - r;
            s = -search(th, &c, lmr_depth, ply+1, -alpha-1, -alpha, 1);
            if (s > alpha && !root_node) {
                nd += s > best + 85 && ply < 2 * th->root_depth;
                nd -= s < best + nd;
                full = nd > lmr_depth;
            } else full = 0;
        }
        if (full) s = -search(th, &c, nd, ply+1, -alpha-1, -alpha, !cut);
        if (pv && (move_index == 1 || (s > alpha && (root_node || s < beta)))) {
            if (m == tt_move && th->root_depth > 8 && tt.depth > 1) nd = imax(nd, 1);
            s = -search(th, &c, nd, ply+1, -beta, -alpha, 0);
        }
        th->nkeys--;
        if (stopped()) return 0;

        if (root_node) {
            u64 used = atomic_load_explicit(&th->nodes, memory_order_relaxed) - nodes_before;
            th->root_total += used;
            if (move_index == 1 || s > alpha) th->root_best_nodes = used;
        }
        if (quiet && nq < 32) quiets[nq++] = m;
        else if (cap && nc < 32) caps[nc++] = m;

        if (s > best) {
            best = s;
            if (root_node) { bm = m; th->rootbest = m; }
            if (pv && !excluded) update_pv(th, ply, m);
        }
        if (s > alpha) {
            alpha = s; bm = m;
            if (s >= beta) { th->cutoffs[ply]++; break; }
            if (depth > 2) depth--;
        }
    }

    if (!move_index) return filtered ? alpha : check ? -MATE + ply : 0;

    if (best >= beta) {
        if (bm && !is_capture(p, bm) && !PROMO(bm)) {
            if (ply && th->stk[ply-1] >= 0) th->counter[us][th->stk[ply-1]] = bm;
            if (nq > 1 || depth >= 2) {
                int diff = imin(best - beta, 256);
                int hb = imin(-113 + 164 * depth + 148 * diff / 64, 2178);
                int hm = -imin(-51 + 160 * depth + 155 * diff / 64, 1844);
                int cb = imin(-105 + 166 * depth + 162 * diff / 64, 2065);
                int cmal = -imin(-50 + 162 * depth + 174 * diff / 64, 2065);
                for (int i = -1; i < nq; i++) {
                    Move q = i < 0 ? bm : quiets[i];
                    if (i >= 0 && q == bm) continue;
                    int idx = pidx(p, q);
                    bump(quiet_entry(th, p, q), i < 0 ? hb : hm);
                    bump(&th->phist[p->pkey % 512][idx], i < 0 ? hb : hm);
                    update_cont(th, ply, idx, i < 0 ? cb : cmal);
                }
            }
            th->killer[ply] = bm;
        }
        if (nc > 1) {
            int bonus = imin(27 + 72 * depth, 2658), malus = -imin(28 + 44 * depth, 1885);
            for (int i = 0; i < nc; i++)
                bump(&th->caph[us][p->pc[FROM(caps[i])]][victim(p, caps[i])][TO(caps[i])], caps[i] == bm ? bonus : malus);
        }
    }
    if (!root_node && best <= old_alpha && th->stk[ply-1] >= 0 && ply >= 1) {
        Move prev = th->mv[ply-1];
        if (prev && p->half && !PROMO(prev))
            update_cont(th, ply-1, th->stk[ply-1], imin(1200, depth * 120 - 100));
    }
    if (!root_node && best >= beta && abs(best) < KNOWN_WIN && abs(alpha) < KNOWN_WIN)
        best = (best * depth + beta) / (depth + 1);
    if (pv) { if (best < tb_min) best = tb_min; if (best > tb_max) best = tb_max; }

    if (!filtered && !stopped()) {
        tt_put(key, bm, to_tt(best, ply), depth, best >= beta ? LOWER : best > old_alpha ? EXACT : UPPER, sev, pv);
        if (!check) {
            int now = adjust_eval(th, p, ply, sev);
            if ((!bm || (!is_capture(p, bm) && !PROMO(bm)) || !see_ge(p, bm, 0)) &&
                ((best < now && best < beta) || (best > now && bm))) {
                int bonus = (best - now) * depth / 4;
                bonus = bonus > 249 ? 249 : bonus < -249 ? -249 : bonus;
                if (bonus) {
                    int16_t *cc;
                    add_corr(&th->pcorr[us][p->pkey % CORR_N], bonus);
                    add_corr(&th->ncorr[us][0][p->nkey[0] % CORR_N], bonus);
                    add_corr(&th->ncorr[us][1][p->nkey[1] % CORR_N], bonus);
                    if ((cc = cont_corr(th, p, ply, 2))) add_corr(cc, bonus);
                    if ((cc = cont_corr(th, p, ply, 4))) add_corr(cc, bonus);
                }
            }
        }
    }
    return best;
}
static int legal_moves(const Pos *p, Move *out) {
    Move l[256];
    int n = gen(p, l), k = 0;
    for (int i = 0; i < n; i++) {
        Pos c = *p;
        make(&c, l[i]);
        if (!in_check(&c, p->side)) out[k++] = l[i];
    }
    return k;
}
static int hashfull(void) {
    int n = 0, buckets = tt_n < 250 ? (int)tt_n : 250;
    for (int i = 0; i < buckets; i++)
        for (int j = 0; j < 4; j++) {
            u64 d = atomic_load_explicit(&TT[i].e[j].d, memory_order_relaxed);
            if (d && (int)((d >> 42) & 63) == tt_gen) n++;
        }
    return n * 1000 / (buckets * 4);
}
static void print_line(const Thread *th, const Line *ln, int depth, int k, long long ms, const char *bound) {
    char sc[48];
    int s = ln->score;
    if (tb_root_score != NOEV && abs(s) <= MATE-1000) s = tb_root_score;
    if (abs(s) > MATE-1000) sprintf(sc, "mate %d", s > 0 ? (MATE-s+1)/2 : -(MATE+s)/2);
    else if (abs(s) > TB_BOUND) sprintf(sc, "cp %d", s > 0 ? 20000 - (TB_WIN_SCORE - s) : -20000 + (TB_WIN_SCORE + s));
    else sprintf(sc, "cp %d", s);
    u64 nodes = total_nodes();
    char out[MAXPLY*6 + 320];
    int o = sprintf(out, "info depth %d seldepth %d multipv %d score %s%s nodes %llu nps %llu hashfull %d tbhits %llu time %lld pv",
                    depth, th->seldepth, k+1, sc, bound, (unsigned long long)nodes,
                    (unsigned long long)(nodes * 1000 / (ms > 0 ? ms : 1)), hashfull(),
                    (unsigned long long)atomic_load(&tbhits), ms);
    Pos c = th->root;
    for (int i = 0; i < ln->len && ln->pv[i]; i++) {
        char mv[8];
        name(&c, ln->pv[i], mv);
        make(&c, ln->pv[i]);
        o += sprintf(out + o, " %s", mv);
    }
    puts(out);
}
static void *worker(void *arg) {
    Thread *th = arg;
    long long start = t_start;
    int stability = 0;
    Move last = 0, moves[256];
    int nroot = legal_moves(&th->root, moves);
    if (nsm) {
        int n = 0;
        for (int i = 0; i < nroot; i++) if (in_smoves(moves[i])) moves[n++] = moves[i];
        nroot = n;
    }
    int nlines = th->id || nroot < 1 ? 1 : multipv < nroot ? multipv : nroot;
    int root_eval = in_check(&th->root, th->root.side) ? NOEV : eval(&th->root);
    for (int d = 1; d <= max_depth && nroot; d++) {
        th->root_depth = d;
        th->root_total = th->root_best_nodes = 0;
        for (int k = 0; k < nlines; k++) {
            Line *ln = &th->lines[k];
            th->nex = k;
            for (int j = 0; j < k; j++) th->rootex[j] = th->tmp[j].move;
            th->roothint = ln->move;
            for (int j = 0; j < k; j++)
                if (th->tmp[j].move == th->roothint) th->roothint = 0;
            int window = 6, alpha = -INF, beta = INF, s, depth = d, prev = ln->score;
            if (d > 1) {
                window += abs(prev) / 17;
                if (abs(prev) <= MATE-1000) {
                    alpha = prev - window < -INF ? -INF : prev - window;
                    beta = prev + window > INF ? INF : prev + window;
                }
            }
            th->rootbest = 0;
            for (;;) {
                s = search(th, &th->root, depth, 0, alpha, beta, 0);
                if (atomic_load(&stop_flag)) break;
                if (s <= alpha) {
                    beta = (alpha + beta + 1) / 2;
                    alpha = alpha - window < -INF ? -INF : alpha - window;
                    depth = d;
                } else if (s >= beta) {
                    beta = beta + window > INF ? INF : beta + window;
                    if (depth > 1 && depth + 5 > d) depth--;
                } else break;
                window += window / 3;
                if (window > 547) window = INF;
            }
            if (atomic_load(&stop_flag)) break;
            Line *t = &th->tmp[k];
            t->score = s;
            t->move = th->pvlen[0] ? th->pv[0][0] : th->rootbest;
            t->len = th->pvlen[0];
            memcpy(t->pv, th->pv[0], t->len * sizeof(Move));
            if (!t->len) { t->pv[0] = t->move; t->len = 1; }
        }
        if (atomic_load(&stop_flag)) {
            if (!th->best && nlines > 1) th->best = th->tmp[0].move;
            break;
        }
        for (int i = 1; i < nlines; i++) {
            Line x = th->tmp[i];
            int j = i;
            for (; j && th->tmp[j-1].score < x.score; j--) th->tmp[j] = th->tmp[j-1];
            th->tmp[j] = x;
        }
        memcpy(th->lines, th->tmp, nlines * sizeof(Line));
        int s = th->lines[0].score;
        th->best = th->lines[0].move; th->score = s; th->done_depth = d;
        stability = th->best == last ? stability + 1 : 0;
        last = th->best;
        if (!th->id) {
            long long now = now_ms();
            for (int k = 0; k < nlines; k++) print_line(th, &th->lines[k], d, k, now - start, "");
            if (mate_limit && s >= MATE - 2*mate_limit) break;
            if (t_soft && !pondering) {
                double scale = 1;
                if (d >= 5) {
                    scale = 1.549 - 0.058 * (stability < 10 ? stability : 10);
                    if (th->root_total)
                        scale *= (1.0 - (double)th->root_best_nodes / (double)th->root_total) * 2.08 + 0.63;
                    if (root_eval != NOEV && abs(s) < KNOWN_WIN) {
                        double complexity = abs(s - root_eval) * log((double)d);
                        if (complexity > 250) complexity = 250;
                        scale *= 0.7 + 0.5 * complexity / 250;
                    }
                }
                if (now_ms() >= t_base + (long long)((t_soft - t_base) * scale)) break;
            }
        }
    }
    th->nex = 0;
    while (!th->id && !atomic_load(&user_stop) && (infinite || atomic_load(&pondering))) {
        struct timespec nap = {0, 1000000};
        nanosleep(&nap, NULL);
    }
    return NULL;
}
static int naive(const Pos *c) {
    Move r[256];
    int n = gen(c, r), worst = INF;
    for (int j = 0; j < n; j++) {
        Pos c2 = *c;
        make(&c2, r[j]);
        if (in_check(&c2, c->side)) continue;
        int v = eval(&c2);
        if (v < worst) worst = v;
    }
    return worst == INF ? 0 : worst;
}

static Move genius(Thread *th, Move best, int score) {
    const Pos *p = &th->root;
    if (!use_genius || multipv > 1 || analyse || eval_random || infinite || atomic_load(&user_stop) || stage != MIDDLE || th->done_depth < 8 || abs(score) > MATE-1000) return best;
    long long now = now_ms(), budget = t_end ? t_end : now + 1000;
    if (now >= budget) return best;
    Move l[256], cand[256];
    int n = gen(p, l), k = 0, nv[256], top = -INF;
    for (int i = 0; i < n; i++) {
        Pos c = *p;
        make(&c, l[i]);
        if (in_check(&c, p->side)) continue;
        cand[k] = l[i];
        nv[k] = naive(&c);
        if (nv[k] > top) top = nv[k];
        k++;
    }

    atomic_store(&stop_flag, 0);
    if (atomic_load(&user_stop)) atomic_store(&stop_flag, 1);
    t_hard = budget;
    th->nex = 0;
    while (!atomic_load(&stop_flag) && now_ms() < budget) {
        int bi = -1;
        for (int i = 0; i < k; i++)
            if (cand[i] != best && top - nv[i] >= 150 && (bi < 0 || nv[i] < nv[bi])) bi = i;
        if (bi < 0) break;
        Pos c = *p;
        make(&c, cand[bi]);
        nv[bi] = INF;
        th->keys[th->nkeys++] = p->key;
        th->stk[0] = pidx(p, cand[bi]);
        th->mv[0] = cand[bi];
        th->sev[0] = NOEV;
        int v = -search(th, &c, th->done_depth - 2, 1, -(score-genius_margin), -(score-genius_margin-1), 1);
        th->nkeys--;
        if (!atomic_load(&stop_flag) && v >= score-genius_margin) {
            char mv[8];
            name(p, cand[bi], mv);
            printf("info string THIEN TAI %s\n", mv);
            return cand[bi];
        }
    }
    return best;
}

static Pos root;
static u64 hist_keys[1024];
static int nhist;
static pthread_t main_th;
static int running;

static Thread *vote(Thread *ts) {
    int b = 0;
    if (multipv > 1) return &ts[0];
    for (int i = 1; i < nthreads; i++) {
        if (!ts[i].done_depth) continue;
        int deeper = ts[i].done_depth > ts[b].done_depth && (ts[i].score > ts[b].score || abs(ts[b].score) <= TB_BOUND);
        int same = ts[i].done_depth == ts[b].done_depth && ts[i].score > ts[b].score;
        int mate = ts[i].score > TB_BOUND && ts[i].score > ts[b].score;
        if (!ts[b].done_depth || deeper || same || mate) b = i;
    }
    return &ts[b];
}

static void *go_thread(void *arg) {
    (void)arg;
    Thread *ts = T;
    for (int i = 0; i < nthreads; i++) {
        Thread *t = &ts[i];
        memset(t, 0, offsetof(Thread, qhist));
        t->id = i; t->root = root; t->nkeys = t->root_n = nhist;
        memcpy(t->keys, hist_keys, nhist * sizeof(u64));
        for (int j = 0; j < MAXPLY + 4; j++) t->stk[j] = -1;
    }
    for (int i = 1; i < nthreads; i++) pthread_create(&ts[i].th, NULL, worker, &ts[i]);
    worker(&ts[0]);
    atomic_store(&stop_flag, 1);
    for (int i = 1; i < nthreads; i++) pthread_join(ts[i].th, NULL);
    Thread *bt = vote(ts);
    if (bt != ts && bt->lines[0].move != ts[0].lines[0].move)
        print_line(bt, &bt->lines[0], bt->done_depth, 0, now_ms() - t_start, "");
    Move best = bt->best ? bt->best : bt->rootbest, legal[256];
    int n = legal_moves(&root, legal);
    if (!best) { if (n) best = nsm ? smoves[0] : legal[0]; }
    else if (!nsm && !max_nodes && !mate_limit && tb_root_score == NOEV)
        best = genius(bt, best, bt->score);
    char s[8] = "0000", ps[8];
    Move reply = 0;
    Pos c = root;
    if (best) {
        name(&root, best, s);
        if (best == bt->lines[0].move && bt->lines[0].len > 1) reply = bt->lines[0].pv[1];
        make(&c, best);
        TTData tt;
        if (!reply && tt_get(c.key, &tt)) reply = tt.m;
        int m = legal_moves(&c, legal), i = 0;
        while (i < m && legal[i] != reply) i++;
        if (i == m) reply = 0;
    }
    if (reply) { name(&c, reply, ps); printf("bestmove %s ponder %s\n", s, ps); }
    else printf("bestmove %s\n", s);
    return NULL;
}
static void finish(int force) {
    if (!running) return;
    if (force) { atomic_store(&user_stop, 1); atomic_store(&stop_flag, 1); }
    pthread_join(main_th, NULL);
    running = 0;
}

static void set_position(char *line) {
    char *mv = strstr(line, " moves "), *fen = strstr(line, "fen ");
    if (mv) *mv = 0;
    from_fen(&root, fen ? fen+4 : "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1");
    nhist = 0;
    if (!mv) return;
    for (char *t = strtok(mv+7, " \r\n"); t; t = strtok(NULL, " \r\n")) {
        Move l[256];
        int n = gen(&root, l);
        for (int i = 0; i < n; i++) {
            char s[8];
            name(&root, l[i], s);
            if (strcmp(s, t)) continue;
            Pos c = root;
            make(&c, l[i]);
            if (in_check(&c, root.side)) continue;
            if (nhist >= 1024) nhist = 0;
            hist_keys[nhist++] = root.key;
            make(&root, l[i]);
            if (!root.half) nhist = 0;
            break;
        }
    }
}

static long long perft(const Pos *p, int d) {
    if (!d) return 1;
    Move l[256];
    int n = gen(p, l);
    long long total = 0;
    for (int i = 0; i < n; i++) {
        Pos c = *p;
        make(&c, l[i]);
        if (!in_check(&c, p->side)) total += perft(&c, d-1);
    }
    return total;
}
static void apply_clock(void) {
    long long now = now_ms();
    t_base = now;
    t_soft = d_soft ? now + d_soft : 0;
    t_hard = d_hard ? now + d_hard : 0;
    t_end  = d_end  ? now + d_end  : 0;
}

static long long arg(const char *line, const char *key, long long def) {
    const char *s = strstr(line, key);
    return s ? atoll(s + strlen(key)) : def;
}

static void setup_root(char *line) {
    Move legal[256];
    int n = legal_moves(&root, legal);
    nsm = 0;
    tb_root_score = NOEV;
    char *s = strstr(line, "searchmoves ");
    if (s)
        for (char *t = strtok(s + 12, " \r\n"); t; t = strtok(NULL, " \r\n"))
            for (int i = 0; i < n; i++) {
                char mv[8];
                name(&root, legal[i], mv);
                if (!strcmp(mv, t) && !in_smoves(legal[i])) smoves[nsm++] = legal[i];
            }
#ifdef SYZYGY
    if (n && TB_LARGEST && !root.castle && CNT(root.occ[0] | root.occ[1]) <= tb_max_pieces()) {
        static unsigned res[TB_MAX_MOVES];
        unsigned r = tb_probe_root(TB_ARGS(&root), root.half, 0, root.ep < 0 ? 0 : root.ep, !root.side, res);
        if (r == TB_RESULT_FAILED || r == TB_RESULT_CHECKMATE || r == TB_RESULT_STALEMATE) return;
        Move set[256], mm[256], suggested = 0;
        int ns = 0, wdl[256], nm = 0, top = -1, dr = tb_rule50;
        for (int i = 0; i < n; i++) if (!nsm || in_smoves(legal[i])) set[ns++] = legal[i];
        for (int j = -1; j < TB_MAX_MOVES; j++) {
            unsigned x = j < 0 ? r : res[j];
            if (x == TB_RESULT_FAILED) break;
            int pr = TB_GET_PROMOTES(x) ? 5 - (int)TB_GET_PROMOTES(x) : 0;
            Move m = TB_GET_FROM(x) | TB_GET_TO(x) << 6 | pr << 12;
            for (int i = 0; i < ns; i++) if (set[i] == m) {
                if (j < 0) suggested = m;
                else { mm[nm] = m; wdl[nm] = TB_GET_WDL(x); if (wdl[nm] > top) top = wdl[nm]; nm++; }
            }
        }
        if (top < 0) return;
        int v = top - 2;
        tb_root_score = v > dr ? TB_WIN_SCORE : v < -dr ? -TB_WIN_SCORE : 0;
        nsm = 0;
        if (v > dr && suggested) smoves[nsm++] = suggested;
        else for (int i = 0; i < nm; i++) if (wdl[i] == top) smoves[nsm++] = mm[i];
        atomic_fetch_add(&tbhits, 1);
    }
#endif
}
static void start_go(char *line) {
    finish(1);
    long long left = arg(line, root.side ? "btime " : "wtime ", -1);
    long long inc = arg(line, root.side ? "binc " : "winc ", 0);
    long long mt = arg(line, "movetime ", -1), mtg = arg(line, "movestogo ", 0), gb = 0;
    int ponder = strstr(line, " ponder") != NULL;
    infinite = strstr(line, " infinite") != NULL;
    max_nodes = (u64)arg(line, "nodes ", 0);
    mate_limit = (int)arg(line, "mate ", 0);
    max_depth = (int)arg(line, "depth ", infinite || ponder || max_nodes || mate_limit ? MAXPLY-1 : MAXPLY/2);
    if (max_depth > MAXPLY-1) max_depth = MAXPLY-1;
    d_hard = d_soft = d_end = 0;
    if (infinite) {}
    else if (mt >= 0) d_hard = mt > 2*move_overhead ? mt - move_overhead : mt/2 + 1;
    else if (left >= 0) {
        int played = nhist;
        double mid = 35, steep = 2.19;
        double moves_left = mtg > 0 ? (double)mtg
            : mid * pow(1.0 + 1.5 * pow(played / 2 / mid, steep), 1.0 / steep) - played / 2;
        if (moves_left < 1) moves_left = 1;
        double base = left / moves_left + inc, ideal = 0.823 * base, hard = 4.5 * base;
        double reserve = move_overhead < 0.75 * left ? move_overhead : 0.75 * left;
        double limit = 0.8 * left < left - reserve ? 0.8 * left : left - reserve;
        if (hard > limit) hard = limit;
        if (ideal > hard) ideal = hard;
        d_soft = ideal > 1 ? (long long)ideal : 1;
        d_hard = hard > 1 ? (long long)hard : 1;
        long long theirs = arg(line, root.side ? "wtime " : "btime ", -1);
        if (theirs >= 0 && mtg != 1 && theirs > left) {
            double adv = (double)(left - theirs) / (1.0 + left + theirs);
            d_soft = (long long)(d_soft * (1.0 + 0.75 * adv));
            if (d_soft < 1) d_soft = 1;
        }
        gb = d_soft * 3 / 2 < d_hard ? d_soft * 3 / 2 : d_hard;
    }
    int st = stage_of(&root);
    if (st != stage) { stage = st; tt_clear(); }
    tt_gen = (tt_gen + 1) & 63;
    atomic_store(&tbhits, 0);
    setup_root(line);
    Move l[256];
    if (legal_moves(&root, l) == 1 && !infinite && !ponder && !max_nodes && !mate_limit) {
        char mv[8];
        name(&root, l[0], mv);
        printf("bestmove %s\n", mv);
        return;
    }
    if (tb_root_score == TB_WIN_SCORE && nsm == 1 && !infinite && !ponder) max_depth = 1;
    d_end = gb ? gb : d_hard;
    if (!gb && use_genius && multipv == 1 && d_end && st == MIDDLE) d_hard = d_end*7/10;
    atomic_store(&stop_flag, 0);
    atomic_store(&user_stop, 0);
    atomic_store(&pondering, ponder);
    t_start = now_ms();
    if (ponder) t_hard = t_soft = t_end = 0;
    else apply_clock();
    running = !pthread_create(&main_th, NULL, go_thread, NULL);
}
static void new_game(void) { tt_clear(); free(T); T = calloc(64, sizeof *T); }

static void bench(int depth) {
    static const char *F[] = {
        // positions taken from Caissa's benchmark list (MIT)
        "1brr2k1/1p3p2/p7/P2N2p1/1P2p2p/2P1P2P/1Q2KPq1/R2R4 w - - 0 32",
        "1R6/8/8/1p5k/1P4p1/n1P5/2r2BK1/8 w - - 33 67",
        "3q3k/r4bp1/5p1p/2pPp3/pr1nB3/3PN1P1/PP4QP/4RRK1 w - - 8 30",
        "5k2/1p2b1p1/p1pn1p1p/P6P/1P2PPN1/2PQ2P1/q3B1K1/8 w - - 2 44",
        "7r/1p1rqpk1/pR2p3/P2pP2p/1P3QpP/2pBP3/2Pn1PP1/3R2K1 w - - 3 25",
        "8/4kpp1/6p1/2br2P1/1p2pP2/pP2P2P/K1P1R3/2B5 w - - 4 33",
        "8/8/7P/5NK1/5PP1/3k1q2/4p3/8 w - - 0 107",
        "r2q2k1/1pp1br2/2n1bpp1/3Np2p/2PpP1nP/PN1P2P1/5PB1/1RBQ1RK1 w - - 1 16",
        "r4rk1/p1pq2bp/2pp2p1/4p1B1/4P3/2NP2PP/PPPQ4/R3K2b w Q - 0 14",
        "rnb1k2r/pp1pbpp1/2p1p2p/7B/4P2n/3P3P/q1PN1PPB/1R1QK1NR w Kkq - 4 5",
    };
    finish(1);
    int t = nthreads, g = use_genius, mp = multipv, er = eval_random;
    nthreads = 1; use_genius = 0; multipv = 1; eval_random = 0;
    u64 nodes = 0;
    long long ms = now_ms();
    int n = sizeof F / sizeof *F;
    for (int i = 0; i < n; i++) {
        char pos[160], go[32];
        new_game();
        snprintf(pos, sizeof pos, "position fen %s", F[i]);
        snprintf(go, sizeof go, "go depth %d", depth);
        printf("info string bench %d/%d %s\n", i+1, n, F[i]);
        set_position(pos);
        start_go(go);
        finish(0);
        nodes += total_nodes();
    }
    ms = now_ms() - ms;
    printf("===========================\nTotal time (ms) : %lld\nNodes searched  : %llu\nNodes/second    : %llu\n",
           ms, (unsigned long long)nodes, (unsigned long long)(nodes * 1000 / (ms > 0 ? ms : 1)));
    nthreads = t; use_genius = g; multipv = mp; eval_random = er;
    new_game();
    char sp[] = "position startpos";
    set_position(sp);
}

static int clampi(long v, int lo, int hi) { return v < lo ? lo : v > hi ? hi : (int)v; }
static void set_option(char *line) {
    char *n = strstr(line, "name "), *v = strstr(line, " value ");
    if (!n) return;
    n += 5;
    line[strcspn(line, "\r\n")] = 0;
    if (v) { *v = 0; v += 7; } else v = "";
    finish(1);
    int on = !strcasecmp(v, "true");
    long x = atol(v);
#define IS(s) (!strcasecmp(n, s))
    if (IS("Threads")) nthreads = clampi(x, 1, 64);
    else if (IS("Hash")) tt_resize(clampi(x, 1, 4096));
    else if (IS("Clear Hash")) new_game();
    else if (IS("MultiPV")) multipv = clampi(x, 1, 256);
    else if (IS("Genius")) use_genius = on;
    else if (IS("GeniusMargin")) genius_margin = clampi(x, 0, 500);
    else if (IS("Move Overhead")) move_overhead = clampi(x, 0, 5000);
    else if (IS("UCI_Chess960")) chess960 = on;
    else if (IS("UCI_AnalyseMode")) analyse = on;
    else if (IS("EvalRandomization")) eval_random = clampi(x, 0, 100);
#ifdef SYZYGY
    else if (IS("SyzygyPath")) {
        if (!tb_init(*v && strcmp(v, "<empty>") ? v : "")) puts("info string khong khoi tao duoc Syzygy");
        else printf("info string Syzygy toi da %u quan\n", TB_LARGEST);
    }
    else if (IS("SyzygyProbeDepth")) tb_probe_depth = clampi(x, 1, 100);
    else if (IS("SyzygyProbeLimit")) tb_probe_limit = clampi(x, 0, 7);
    else if (IS("Syzygy50MoveRule")) tb_rule50 = on;
#endif
#undef IS
}

static void print_uci(void) {
    puts("id name DAMN 6\nid author noodcon0312\n"
         "option name Threads type spin default 1 min 1 max 64\n"
         "option name Hash type spin default 64 min 1 max 4096\n"
         "option name Clear Hash type button\n"
         "option name MultiPV type spin default 1 min 1 max 256\n"
         "option name Ponder type check default false\n"
         "option name Genius type check default true\n"
         "option name GeniusMargin type spin default 0 min 0 max 500\n"
         "option name Move Overhead type spin default 30 min 0 max 5000\n"
         "option name UCI_Chess960 type check default false\n"
         "option name UCI_AnalyseMode type check default false\n"
         "option name EvalRandomization type spin default 0 min 0 max 100");
#ifdef SYZYGY
    puts("option name SyzygyPath type string default <empty>\n"
         "option name SyzygyProbeDepth type spin default 1 min 1 max 100\n"
         "option name SyzygyProbeLimit type spin default 7 min 0 max 7\n"
         "option name Syzygy50MoveRule type check default true");
#endif
    puts("uciok");
}
int main(int argc, char **argv) {
    static char line[65536];
    init();
    for (int d = 1; d < 64; d++)
        for (int m = 1; m < 64; m++) {
            RED_Q[d][m] = (int)(1024 * (0.553 + 0.430 * log(d) * log(m)));
            RED_C[d][m] = (int)(1024 * (0.673 + 0.420 * log(d) * log(m)));
        }
    random_seed = (u64)now_ms() * 0x9E3779B97F4A7C15ULL;
    T = calloc(64, sizeof *T);
    tt_resize(64);
    char sp[] = "position startpos";
    set_position(sp);
    setvbuf(stdout, NULL, _IONBF, 0);
    if (argc > 1 && !strcmp(argv[1], "bench")) { bench(argc > 2 ? atoi(argv[2]) : 12); return 0; }
    while (fgets(line, sizeof line, stdin)) {
        if (!strncmp(line, "quit", 4)) break;
        if (!strncmp(line, "stop", 4)) finish(1);
        else if (!strncmp(line, "ponderhit", 9)) {
            if (running && pondering) { apply_clock(); atomic_store(&pondering, 0); }
        }
        else if (!strncmp(line, "setoption", 9)) set_option(line);
        else if (!strncmp(line, "isready", 7)) puts("readyok");
        else if (!strncmp(line, "ucinewgame", 10)) { finish(1); new_game(); }
        else if (!strncmp(line, "uci", 3)) print_uci();
        else if (!strncmp(line, "position", 8)) { finish(1); set_position(line); }
        else if (!strncmp(line, "perft ", 6)) { finish(1); printf("%lld\n", perft(&root, atoi(line+6))); }
        else if (!strncmp(line, "bench", 5)) bench(atoi(line+5) > 0 ? atoi(line+5) : 12);
        else if (!strncmp(line, "go", 2)) start_go(line);
    }
    finish(!feof(stdin) || infinite || pondering);
    return 0;
}

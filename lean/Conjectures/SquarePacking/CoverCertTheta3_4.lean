import Mathlib
import Conjectures.SquarePacking.CoverCertSound

/-!
# 一个完整的、`decide` 可核的覆盖证书实例（`θ' = 3.24°`）

`CoverCertSound.no_seventeen` 是抽象内核；这个文件把它**实例化**，从而打通
"证书数据 ⇒ 覆盖成立 ⇒ 装填结论" 的整条链，且每一环都由内核检查：
没有 `native_decide`、没有 `sorry`。

数据来自 `cert_theta3_4.csv`（`p = 53`、`q = 3`、`s = 14`、`L = 20000`、
16 个方块、总权重 320000）。在 16 方块的那几族里挑了旋转最明显的一份：
`R` 是真正倾斜的平行四边形，不是轴对齐的正方形，所以覆盖判据不是平凡的。

## 链条

1. `M z = (53 z₁ + 3 z₂, -3 z₁ + 53 z₂)`，`M` 是 `√(53²+3²)` 倍的旋转；
   `R := M([0,1]²)`。于是 `‖v‖_{θ'} = ‖M v‖_∞ / |u|`，其中 `tan θ' = 3/53`。
2. 证书：16 个边长 14、左下角在整数格上的方块，各权重 20000；
   总权重 `320000 < 340000 = 17 · 20000`。
3. `reg`：**整数**分离轴判据。在四条轴 `(1,0)`、`(0,1)`、`(3,53)`、`(-53,3)` 上，
   闭单位格与 `R` 的投影区间必须相交。这是"格与 `R` 相交"的**必要**条件，
   所以 `reg` 是所需区域的一个**超集** —— 超集方向才是安全的（多查不亏）。
4. `reg_of_cell`：`z ∈ R ∩ cell i j ⇒ reg i j`。全部是初等的线性不等式，
   连 `⌊·⌋` 都不需要。
5. `cover_check`：`reg` 上每个格被覆盖权重 `≥ L`，由 `decide` 内核核
   （`58 × 58 = 3364` 个候选格，其中 2936 个满足 `reg`）。
6. `no_seventeen_theta3_4`：单位正方形里放不下 17 个两两 `‖·‖_{θ'}` 距离
   `> 14/|u| ≈ 0.263729` 的点。

## 与其余 18 份证书的关系

第 3–5 步是唯一依赖具体数据的部分。换一份证书只需换 `boxes`、`S`、`L`、
`M` 与 `reg` 里的常数 —— `reg` 的常数由 `R` 四条边的法向投影直接算出。
大证书（例如 233 方块的 `37.5°`）的 `decide` 规模约 `10⁶` 次比较，需要另想办法；
见 `theta-cert.md` §7。
-/

namespace CoverCert.Theta3_4

/-! ### 数据 -/

/-- 方块边长。 -/
def S : ℕ := 14

/-- 每个格的覆盖权重下限。 -/
def L : ℕ := 20000

/-- 16 个方块的左下角（全部在整数格上）。 -/
def boxes : Finset (ℤ × ℤ) :=
  (([(-1, -1), (0, 12), (1, 26), (1, 40),
     (13, -2), (14, 12), (15, 26), (15, 40),
     (27, -4), (27, 10), (28, 24), (29, 38),
     (41, -4), (41, 10), (42, 24), (43, 38)] : List (ℤ × ℤ))).toFinset

/-- 权重函数（本证书里全相等）。 -/
def w : ℤ × ℤ → ℕ := fun _ => 20000

/-! ### 平行四边形与整数判据 -/

/-- `M` 把单位正方形映成平行四边形 `R`；它是 `√(53²+3²)` 倍的旋转。 -/
def M (z : ℝ × ℝ) : ℝ × ℝ := (53 * z.1 + 3 * z.2, -(3 : ℝ) * z.1 + 53 * z.2)

/-- `R = M([0,1]²)`。 -/
def R : Set (ℝ × ℝ) :=
  {z | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
        z.1 = 53 * a + 3 * b ∧ z.2 = -(3 : ℝ) * a + 53 * b}

/-- 整数分离轴判据。四条轴上的投影区间相交，是"闭单位格与 `R` 相交"的必要条件。

* 轴 `(1,0)`：`R` 投影到 `[0,56]`，格投影到 `[i,i+1]`。
* 轴 `(0,1)`：`R` 投影到 `[-3,53]`，格投影到 `[j,j+1]`。
* 轴 `(3,53)`（边 `(53,-3)` 的法向）：`R` 投影到 `[0,2818]`，格投影到 `[3i+53j, 3i+53j+56]`。
* 轴 `(-53,3)`（边 `(3,53)` 的法向）：`R` 投影到 `[-2818,0]`，格投影到 `[-53i+3j-53, -53i+3j+3]`。
-/
abbrev reg (i j : ℤ) : Prop :=
  i ≤ 56 ∧ -1 ≤ i ∧ j ≤ 53 ∧ -4 ≤ j ∧
    3 * i + 53 * j ≤ 2818 ∧ -56 ≤ 3 * i + 53 * j ∧
    -53 * i + 3 * j ≤ 53 ∧ -2821 ≤ -53 * i + 3 * j

/-- **几何步**：若 `z ∈ R` 且 `z` 落在闭格 `[i,i+1] × [j,j+1]` 里，则 `reg i j`。

只用了 `a, b ∈ [0,1]` 与四个线性界，没有用到任何取整。 -/
theorem reg_of_cell {z : ℝ × ℝ} (hz : z ∈ R) {i j : ℤ}
    (h1 : (i : ℝ) ≤ z.1) (h2 : z.1 ≤ (i : ℝ) + 1)
    (h3 : (j : ℝ) ≤ z.2) (h4 : z.2 ≤ (j : ℝ) + 1) : reg i j := by
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hx, hy⟩ := hz
  have hx0 : (0 : ℝ) ≤ z.1 := by rw [hx]; nlinarith
  have hx1 : z.1 ≤ 56 := by rw [hx]; nlinarith
  have hy0 : (-3 : ℝ) ≤ z.2 := by rw [hy]; nlinarith
  have hy1 : z.2 ≤ 53 := by rw [hy]; nlinarith
  -- 两条斜轴上的投影值
  have h35 : 3 * z.1 + 53 * z.2 = 2818 * b := by rw [hx, hy]; ring
  have h53 : -53 * z.1 + 3 * z.2 = -2818 * a := by rw [hx, hy]; ring
  unfold reg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (i : ℝ) ≤ 56 by linarith)
  · exact_mod_cast (show (-1 : ℝ) ≤ (i : ℝ) by linarith)
  · exact_mod_cast (show (j : ℝ) ≤ 53 by linarith)
  · exact_mod_cast (show (-4 : ℝ) ≤ (j : ℝ) by linarith)
  · have : ((3 * i + 53 * j : ℤ) : ℝ) ≤ 2818 := by push_cast; nlinarith
    exact_mod_cast this
  · have : (-56 : ℝ) ≤ ((3 * i + 53 * j : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : ((-53 * i + 3 * j : ℤ) : ℝ) ≤ 53 := by push_cast; nlinarith
    exact_mod_cast this
  · have : (-2821 : ℝ) ≤ ((-53 * i + 3 * j : ℤ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this

/-! ### 覆盖检查（内核 `decide`） -/

/-- 一个格子的覆盖检查。 -/
def cellOk (i j : ℤ) : Bool :=
  decide (L ≤ ∑ b ∈ boxes.filter (fun b => CoverCert.covers b S i j), w b)

/-- `Fin 58` 的第 `i` 个整数列，即 `i - 1`（覆盖 `-1 … 56`）。 -/
def cI (i : Fin 58) : ℤ := ((i : ℕ) : ℤ) - 1

/-- `Fin 58` 的第 `j` 个整数行，即 `j - 4`（覆盖 `-4 … 53`）。 -/
def cJ (j : Fin 58) : ℤ := ((j : ℕ) : ℤ) - 4

/-- 由整数列号造回 `Fin 58` 的下标。 -/
def finI (i : ℤ) (h0 : 0 ≤ i + 1) (h1 : i + 1 < 58) : Fin 58 :=
  ⟨(i + 1).toNat, by
    have hz : (((i + 1).toNat : ℕ) : ℤ) = i + 1 := Int.toNat_of_nonneg h0
    omega⟩

/-- 由整数行号造回 `Fin 58` 的下标。 -/
def finJ (j : ℤ) (h0 : 0 ≤ j + 4) (h1 : j + 4 < 58) : Fin 58 :=
  ⟨(j + 4).toNat, by
    have hz : (((j + 4).toNat : ℕ) : ℤ) = j + 4 := Int.toNat_of_nonneg h0
    omega⟩

lemma cI_finI (i : ℤ) (h0 : 0 ≤ i + 1) (h1 : i + 1 < 58) : cI (finI i h0 h1) = i := by
  have hz : (((i + 1).toNat : ℕ) : ℤ) = i + 1 := Int.toNat_of_nonneg h0
  simp only [cI, finI]
  omega

lemma cJ_finJ (j : ℤ) (h0 : 0 ≤ j + 4) (h1 : j + 4 < 58) : cJ (finJ j h0 h1) = j := by
  have hz : (((j + 4).toNat : ℕ) : ℤ) = j + 4 := Int.toNat_of_nonneg h0
  simp only [cJ, finJ]
  omega

/-- **覆盖检查**：内核求值，3364 个候选格。

量化写成 `Fin 58`（有 `Fintype`）而不是 `∀ i ∈ Finset.Icc …`：
后者在 `ℤ` 上是无限全称，合成不出 `Decidable` 实例，`decide` 用不了。 -/
theorem cover_check_fin :
    ∀ i : Fin 58, ∀ j : Fin 58,
      reg (cI i) (cJ j) → L ≤ ∑ b ∈ boxes.filter (fun b => CoverCert.covers b S (cI i) (cJ j)), w b := by
  decide

/-- 判据区域内每个闭格的覆盖权重都 `≥ L`。 -/
theorem cover_check (i j : ℤ) (hi1 : -1 ≤ i) (hi2 : i ≤ 56) (hj1 : -4 ≤ j) (hj2 : j ≤ 53)
    (hreg : reg i j) :
    L ≤ ∑ b ∈ boxes.filter (fun b => CoverCert.covers b S i j), w b := by
  have h0 : (0 : ℤ) ≤ i + 1 := by linarith
  have h1 : i + 1 < 58 := by linarith
  have h2 : (0 : ℤ) ≤ j + 4 := by linarith
  have h3 : j + 4 < 58 := by linarith
  have h := cover_check_fin (finI i h0 h1) (finJ j h2 h3)
  rw [cI_finI i h0 h1, cJ_finJ j h2 h3] at h
  exact h hreg

/-- 总权重低于 17 个格子的预算。 -/
theorem sum_check : ∑ b ∈ boxes, w b < 17 * L := by
  decide

/-! ### 主结论 -/

/-- `‖M z‖_∞`，即 `|u| · ‖z‖_{θ'}`。 -/
def Nu (z : ℝ × ℝ) : ℝ := max |(M z).1| |(M z).2|

/-- **单位正方形里放不下 17 个 `θ'` 方向两两相距 `> 14/|u|` 的点。**

这里 `14/|u| = 14/√(53²+3²) ≈ 0.263729`。 -/
theorem no_seventeen_theta3_4 :
    ¬ ∃ pts : Fin 17 → ℝ × ℝ,
        (∀ k, (pts k).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (pts k).2 ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k l, k ≠ l → (S : ℝ) < Nu (pts k - pts l)) := by
  rintro ⟨pts, hsq, hsep⟩
  -- 覆盖假设：格与 `R` 相交 ⇒ 覆盖权重够
  have hcov : ∀ (i j : ℤ), (CoverCert.cell i j ∩ R).Nonempty →
      L ≤ ∑ b ∈ boxes.filter (fun b => CoverCert.covers b S i j), w b := by
    rintro i j ⟨z, hzcell, hzR⟩
    obtain ⟨c1, c2, c3, c4⟩ := hzcell
    have hreg : reg i j := reg_of_cell hzR c1 c2 c3 c4
    exact cover_check i j hreg.2.1 hreg.1 hreg.2.2.2.1 hreg.2.2.1 hreg
  refine CoverCert.no_seventeen R boxes w S L (by decide) hcov sum_check
    (fun k => M (pts k)) ?_ ?_
  · -- `M` 把单位正方形送进 `R`
    intro k
    obtain ⟨h1, h2⟩ := hsq k
    exact ⟨(pts k).1, (pts k).2, h1.1, h1.2, h2.1, h2.2, rfl, rfl⟩
  · -- `Nu (v_k - v_l)` 就是 `‖M v_k - M v_l‖_∞`（`M` 线性）
    intro k l hne
    have h := hsep k l hne
    have hM1 : (M (pts k - pts l)).1 = (M (pts k)).1 - (M (pts l)).1 := by
      simp only [M, Prod.fst_sub, Prod.snd_sub]; ring
    have hM2 : (M (pts k - pts l)).2 = (M (pts k)).2 - (M (pts l)).2 := by
      simp only [M, Prod.fst_sub, Prod.snd_sub]; ring
    simp only [Nu, hM1, hM2] at h
    exact h

end CoverCert.Theta3_4

#print axioms CoverCert.Theta3_4.cover_check_fin
#print axioms CoverCert.Theta3_4.no_seventeen_theta3_4

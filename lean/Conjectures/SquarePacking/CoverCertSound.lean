import Mathlib

/-!
# 覆盖证书 ⇒ 17 点不可能：抽象健全性引理

这条引理是"整数分数覆盖证书"的全部逻辑内核，**与具体证书数据无关**。它补的正是
`HymnOfLight` 在 #6934 §5 第 2 条指出的缺口："判定通过 ⇒ 覆盖成立"。

设定
----
* `R ⊆ ℝ²`：整数格多边形（我们的情形是平行四边形 `M([0,1]²)`）。
* 一族**边长 `s`、左下角在整数格上**的方块 `box`，整数权重 `w b ≥ 0`。
* **覆盖条件**：每个与 `R` 相交的闭单位格 `cell i j`，被覆盖权重 `≥ L`。
* **预算**：`∑ w < 17 L`。

结论：`R` 里放不下 17 个两两 `‖·‖_∞` 距离 `> s` 的点。

证明：点 ↦ 它所在的单位格（用 `⌊·⌋`）。两两距离 `> s ≥ 1` ⇒ 落在不同格（同格的 `L∞` 直径是 1）。
每格拿到权重 `≥ L`，故总和 `≥ 17L`；而一个方块至多含一个点，故每个方块至多被算一次，
总和 `≤ ∑ w`。矛盾。

注：这里必须是**严格** `> s`（同格两点可以恰好相距 1，而 `1 ≤ s`），
所以证书给出的结论是 `Δ ≤ s/|u|`（非严格），这也与文档里的写法一致。
-/

namespace CoverCert

/-- 闭单位格 `[i,i+1] × [j,j+1]`。 -/
def cell (i j : ℤ) : Set (ℝ × ℝ) :=
  {p | (i : ℝ) ≤ p.1 ∧ p.1 ≤ (i : ℝ) + 1 ∧ (j : ℝ) ≤ p.2 ∧ p.2 ≤ (j : ℝ) + 1}

/-- 边长 `s` 的闭方块，左下角 `(bx,byy)`。 -/
def box (bx byy : ℤ) (s : ℕ) : Set (ℝ × ℝ) :=
  {p | (bx : ℝ) ≤ p.1 ∧ p.1 ≤ (bx : ℝ) + (s : ℝ) ∧
       (byy : ℝ) ≤ p.2 ∧ p.2 ≤ (byy : ℝ) + (s : ℝ)}

/-- 方块覆盖整个闭格。 -/
abbrev covers (b : ℤ × ℤ) (s : ℕ) (i j : ℤ) : Prop :=
  b.1 ≤ i ∧ i + 1 ≤ b.1 + (s : ℤ) ∧ b.2 ≤ j ∧ j + 1 ≤ b.2 + (s : ℤ)

lemma cell_subset_box {b : ℤ × ℤ} {s : ℕ} {i j : ℤ} (h : covers b s i j) :
    cell i j ⊆ box b.1 b.2 s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro ⟨x, y⟩ ⟨hx1, hx2, hy1, hy2⟩
  have h1' : (b.1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h1
  have h2' : (i : ℝ) + 1 ≤ (b.1 : ℝ) + (s : ℝ) := by exact_mod_cast h2
  have h3' : (b.2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h3
  have h4' : (j : ℝ) + 1 ≤ (b.2 : ℝ) + (s : ℝ) := by exact_mod_cast h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 同格两点的 `L∞` 距离 `≤ 1`。 -/
lemma cell_dist_le_one {i j : ℤ} {p q : ℝ × ℝ} (hp : p ∈ cell i j) (hq : q ∈ cell i j) :
    max |p.1 - q.1| |p.2 - q.2| ≤ 1 := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  refine max_le ?_ ?_
  · rw [abs_sub_le_iff]; constructor <;> linarith
  · rw [abs_sub_le_iff]; constructor <;> linarith

/-- 方块内两点的 `L∞` 距离 `≤ s`。 -/
lemma box_dist_le {b : ℤ × ℤ} {s : ℕ} {p q : ℝ × ℝ}
    (hp : p ∈ box b.1 b.2 s) (hq : q ∈ box b.1 b.2 s) :
    max |p.1 - q.1| |p.2 - q.2| ≤ (s : ℝ) := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  refine max_le ?_ ?_
  · rw [abs_sub_le_iff]; constructor <;> linarith
  · rw [abs_sub_le_iff]; constructor <;> linarith

/-- 点所在闭格的坐标。 -/
noncomputable def cellOf (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)

lemma mem_cell_cellOf (p : ℝ × ℝ) : p ∈ cell (cellOf p).1 (cellOf p).2 := by
  have h1 : (cellOf p).1 = ⌊p.1⌋ := rfl
  have h2 : (cellOf p).2 = ⌊p.2⌋ := rfl
  rw [cell, Set.mem_ofPred_eq, h1, h2]
  refine ⟨Int.floor_le _, ?_, Int.floor_le _, ?_⟩
  · have := Int.lt_floor_add_one p.1; linarith
  · have := Int.lt_floor_add_one p.2; linarith

/-- **主引理。** -/
theorem no_seventeen
    (R : Set (ℝ × ℝ))
    (boxes : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℕ) (s L : ℕ)
    (hs : 1 ≤ s)
    (hcov : ∀ (i j : ℤ), (cell i j ∩ R).Nonempty →
      L ≤ ∑ b ∈ boxes.filter (fun b => covers b s i j), w b)
    (hsum : ∑ b ∈ boxes, w b < 17 * L)
    (pts : Fin 17 → ℝ × ℝ) (hR : ∀ k, pts k ∈ R)
    (hsep : ∀ k l, k ≠ l → (s : ℝ) < max |(pts k).1 - (pts l).1| |(pts k).2 - (pts l).2|) :
    False := by
  classical
  set c : Fin 17 → ℤ × ℤ := fun k => cellOf (pts k) with hc
  have hmem : ∀ k, pts k ∈ cell (c k).1 (c k).2 := fun k => mem_cell_cellOf (pts k)
  have hinter : ∀ k, (cell (c k).1 (c k).2 ∩ R).Nonempty :=
    fun k => ⟨pts k, hmem k, hR k⟩
  -- 不同点必在不同格（否则同格，`L∞` 距离 ≤ 1 ≤ s，与 `> s` 矛盾）
  have hdiff : ∀ k l, k ≠ l → c k ≠ c l := by
    intro k l hne hEq
    have h1 : pts k ∈ cell (c l).1 (c l).2 := hEq ▸ hmem k
    have h2 := cell_dist_le_one h1 (hmem l)
    have h3 := hsep k l hne
    have h4 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  -- 每格权重 ≥ L
  have hper : ∀ k, L ≤ ∑ b ∈ boxes.filter (fun b => covers b s (c k).1 (c k).2), w b :=
    fun k => hcov (c k).1 (c k).2 (hinter k)
  -- 一个方块至多服务一个点
  have hone : ∀ b ∈ boxes,
      (Finset.univ.filter (fun k => covers b s (c k).1 (c k).2)).card ≤ 1 := by
    intro b _
    refine Finset.card_le_one.mpr ?_
    intro k hk l hl
    by_contra hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    have h1 : pts k ∈ box b.1 b.2 s := cell_subset_box hk (hmem k)
    have h2 : pts l ∈ box b.1 b.2 s := cell_subset_box hl (hmem l)
    have h3 := box_dist_le h1 h2
    have h4 := hsep k l hne
    linarith
  -- 双重计数
  have hper' : ∀ k, L ≤ ∑ b ∈ boxes, if covers b s (c k).1 (c k).2 then w b else 0 := by
    intro k; rw [← Finset.sum_filter]; exact hper k
  have hswap : ∑ k : Fin 17, ∑ b ∈ boxes, (if covers b s (c k).1 (c k).2 then w b else 0)
      = ∑ b ∈ boxes, ∑ k : Fin 17, (if covers b s (c k).1 (c k).2 then w b else 0) :=
    Finset.sum_comm
  have hcount : ∀ b ∈ boxes,
      ∑ k : Fin 17, (if covers b s (c k).1 (c k).2 then w b else 0)
        = w b * (Finset.univ.filter (fun k => covers b s (c k).1 (c k).2)).card := by
    intro b _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
        mul_comm]
  have hbig : (17 : ℕ) * L ≤ ∑ b ∈ boxes,
      w b * (Finset.univ.filter (fun k => covers b s (c k).1 (c k).2)).card := by
    calc (17 : ℕ) * L = ∑ _k : Fin 17, L := by simp
      _ ≤ ∑ k : Fin 17, ∑ b ∈ boxes, (if covers b s (c k).1 (c k).2 then w b else 0) :=
          Finset.sum_le_sum (fun k _ => hper' k)
      _ = ∑ b ∈ boxes, ∑ k : Fin 17, (if covers b s (c k).1 (c k).2 then w b else 0) := hswap
      _ = ∑ b ∈ boxes,
            w b * (Finset.univ.filter (fun k => covers b s (c k).1 (c k).2)).card :=
          Finset.sum_congr rfl hcount
  have hsmall : ∑ b ∈ boxes,
      w b * (Finset.univ.filter (fun k => covers b s (c k).1 (c k).2)).card
        ≤ ∑ b ∈ boxes, w b := by
    refine Finset.sum_le_sum ?_
    intro b hb
    calc w b * (Finset.univ.filter (fun k => covers b s (c k).1 (c k).2)).card
        ≤ w b * 1 := Nat.mul_le_mul_left _ (hone b hb)
      _ = w b := Nat.mul_one _
  omega

end CoverCert

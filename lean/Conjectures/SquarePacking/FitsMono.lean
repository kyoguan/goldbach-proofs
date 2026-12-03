import Mathlib

/-!
# `fits_mono`：17 个可自由旋转单位正方形装填的单调性

任务台 `L-square-packing-seventeen-upper-46755`（fits 17 (9351/2000)）与
`L-square-packing-cut-999e869c421b8b37974bf782`（¬fits 17 (467553/100000)）互斥：
`9351/2000 = 4.6755 ≤ 4.67553 = 467553/100000`，而 `fits` 对边长单调。

这里把 `fits` 提成独立定义，并给出可复用的 `fits_mono` 与 `desk_conflict`。
定义与任务语句逐字一致（`inside` / `fits` 都是任务里的 `let`）。
-/

namespace Sq17

/-- 点 (X,Y) 落在以 (x,y) 为中心、方向 (a,b) 的单位正方形内部。 -/
def inside (x y a b X Y : ℝ) : Prop :=
  |a * (X - x) + b * (Y - y)| < 1 / 2 ∧ |(-b) * (X - x) + a * (Y - y)| < 1 / 2

/-- 17 个可自由旋转的单位正方形装进边长 `s` 的正方形。 -/
def fits (n : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ x y a b : Fin n → ℝ,
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (s - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (s - y i)) ∧
    (∀ i j, i ≠ j → ∀ X Y : ℝ,
      inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y)

/-- `fits` 对边长单调：盒子变大，中心离墙的要求变松，故同一构型仍可用。 -/
theorem fits_mono {n : ℕ} {s s' : ℝ} (h : s ≤ s') (hf : fits n s) : fits n s' := by
  obtain ⟨hs, x, y, a, b, hcon, hdis⟩ := hf
  refine ⟨le_trans hs h, x, y, a, b, ?_, hdis⟩
  intro i
  obtain ⟨hu, h1, h2, h3, h4⟩ := hcon i
  exact ⟨hu, h1, by linarith, h3, by linarith⟩

/-- 两个任务不能同时成立。 -/
theorem desk_conflict :
    fits 17 (9351 / 2000 : ℝ) → ¬ fits 17 (467553 / 100000 : ℝ) → False := by
  intro h1 h2
  exact h2 (fits_mono (by norm_num) h1)

/-- 反向使用：`¬ fits` 对**大**边长成立时，对**小**边长也成立。
    （`fits` 单调递增 ⇒ 其否定单调递减。这是把 4.661 处的否证推到 4.67553 的那一步。） -/
theorem not_fits_anti {n : ℕ} {s s' : ℝ} (h : s ≤ s') (hf : ¬ fits n s') : ¬ fits n s :=
  fun hs => hf (fits_mono h hs)

end Sq17

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace Disclosure

variable {S I A : Type} [Fintype S] [Fintype I]

def Experiment (p : S → ℝ) (w : I → ℝ) (q : I → S → ℝ) : Prop :=
  ∃ K : S → I → ℝ, (∀ s, K s ∈ stdSimplex ℝ I) ∧ ∀ s i, p s * K s i = w i * q i s

theorem splitting {p : S → ℝ} {w : I → ℝ} {q : I → S → ℝ}
    (hp : p ∈ stdSimplex ℝ S) (hw : w ∈ stdSimplex ℝ I)
    (hq : ∀ i, q i ∈ stdSimplex ℝ S) :
    (∑ i, w i • q i) = p ↔ Experiment p w q := by
  have coord (s : S) : (∑ i, w i • q i) s = ∑ i, w i * q i s := by
    simp [Finset.sum_apply]
  constructor
  · intro h
    have hsum (s : S) : ∑ i, w i * q i s = p s := (coord s).symm.trans (congrFun h s)
    refine ⟨fun s i => if p s = 0 then w i else w i * q i s / p s, ?_, ?_⟩
    · intro s
      by_cases hs : p s = 0
      · simpa [hs] using hw
      · simp only [if_neg hs]
        exact ⟨fun i => div_nonneg (mul_nonneg (hw.1 i) ((hq i).1 s)) (hp.1 s),
          by simp only [div_eq_mul_inv, ← sum_mul, hsum, mul_inv_cancel₀ hs]⟩
    · intro s i
      by_cases hs : p s = 0
      · have hle := single_le_sum (f := fun j => w j * q j s)
          (fun j _ => mul_nonneg (hw.1 j) ((hq j).1 s)) (mem_univ i)
        rw [hsum, hs] at hle
        rw [hs, zero_mul]
        exact le_antisymm (mul_nonneg (hw.1 i) ((hq i).1 s)) hle
      · simp only [if_neg hs, mul_div_cancel₀ _ hs]
  · rintro ⟨K,hK,h⟩
    funext s
    rw [coord]
    simp_rw [← h, ← mul_sum, (hK s).2, mul_one]

omit [Fintype I] in
theorem marginal {p : S → ℝ} {w : I → ℝ} {q : I → S → ℝ} {K : S → I → ℝ}
    (hq : ∀ i, q i ∈ stdSimplex ℝ S) (h : ∀ s i, p s * K s i = w i * q i s) (i : I) :
    ∑ s, p s * K s i = w i := by
  simp_rw [h, ← mul_sum, (hq i).2, mul_one]

def Returns (q : A → S → ℝ) (v : A → ℝ) (p : S → ℝ) (n : ℕ) : Set ℝ :=
  {r | ∃ (w : Fin n → ℝ) (x : Fin n → A), w ∈ stdSimplex ℝ (Fin n) ∧
    ∑ i, w i • q (x i) = p ∧ ∑ i, w i * v (x i) = r}

omit [Fintype S] in
theorem reindex (q : A → S → ℝ) (v : A → ℝ) {w : I → ℝ} (x : I → A)
    (hw : w ∈ stdSimplex ℝ I) :
    ∑ i, w i * v (x i) ∈ Returns q v (∑ i, w i • q (x i)) (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  exact ⟨w ∘ e, x ∘ e, ⟨fun i => hw.1 _, (e.sum_comp w).trans hw.2⟩,
    e.sum_comp (fun i => w i • q (x i)), e.sum_comp (fun i => w i * v (x i))⟩

theorem direction (z : I → S → ℝ) (y : I → ℝ)
    (hz : ∀ i, z i ∈ stdSimplex ℝ S) (hc : Fintype.card S < Fintype.card I) :
    ∃ g : I → ℝ, (∑ i, g i • z i) = 0 ∧ (∑ i, g i) = 0 ∧
      (∑ i, g i * y i) ≤ 0 ∧ ∃ i ∈ univ, 0 < g i := by
  have hn : ¬LinearIndependent ℝ z := by
    intro h
    exact hc.not_ge (by simpa [Module.finrank_pi] using h.fintype_card_le_finrank)
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  have hsum : ∑ i, g i = 0 := by
    calc
      _ = ∑ i, ∑ s, g i * z i s := sum_congr rfl fun i _ => by rw [← mul_sum, (hz i).2, mul_one]
      _ = ∑ s, (∑ i, g i • z i) s := by rw [sum_comm]; simp [sum_apply]
      _ = 0 := by rw [hg]; simp
  rcases le_total (∑ i, g i * y i) 0 with h | h
  · exact ⟨g,hg,hsum,h,exists_pos_of_sum_zero_of_exists_nonzero g hsum ⟨j,mem_univ _,hj⟩⟩
  · have hs : ∑ i, -g i = 0 := by simp [hsum]
    exact ⟨fun i => -g i, by simp [neg_smul,hg], hs, by simp [neg_mul,h],
      exists_pos_of_sum_zero_of_exists_nonzero _ hs ⟨j,mem_univ _,neg_ne_zero.mpr hj⟩⟩

theorem compress (q : A → S → ℝ) (v : A → ℝ) (hq : ∀ a, q a ∈ stdSimplex ℝ S)
    {w : I → ℝ} (x : I → A) (hw : w ∈ stdSimplex ℝ I) :
    ∃ n ≤ Fintype.card S, ∃ r ∈ Returns q v (∑ i, w i • q (x i)) n,
      ∑ i, w i * v (x i) ≤ r := by
  classical
  suffices ∀ k : ℕ, Fintype.card I ≤ k →
      ∃ n ≤ Fintype.card S, ∃ r ∈ Returns q v (∑ i, w i • q (x i)) n,
        ∑ i, w i * v (x i) ≤ r from this _ le_rfl
  intro k
  induction k using Nat.strong_induction_on generalizing I with
  | h k ih =>
    intro hk
    by_cases hc : Fintype.card I ≤ Fintype.card S
    · exact ⟨_,hc,_,reindex q v x hw,le_rfl⟩
    obtain ⟨g,hg,hs,hy,hpos⟩ := direction (q ∘ x) (v ∘ x) (fun i => hq _) (lt_of_not_ge hc)
    simp only [Function.comp_apply] at hg hy
    let t := univ.filter fun i => 0 < g i
    obtain ⟨i,hi,hm⟩ := t.exists_min_image (fun j => w j / g j)
      (by obtain ⟨j,hj,hg'⟩ := hpos; exact ⟨j,mem_filter.mpr ⟨hj,hg'⟩⟩)
    have hgi := (mem_filter.mp hi).2
    let c := w i / g i
    have hcn : 0 ≤ c := div_nonneg (hw.1 i) hgi.le
    let u := fun j => w j - c * g j
    have hui : u i = 0 := by simp [u,c,hgi.ne']
    have hu (j : I) : 0 ≤ u j := by
      apply sub_nonneg.mpr
      by_cases hj : 0 < g j
      · exact (le_div_iff₀ hj).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hcn (not_lt.mp hj)).trans (hw.1 j)
    let b := univ.erase i
    have hb : Fintype.card b < k := by
      rw [Fintype.card_coe]
      exact lt_of_lt_of_le (card_erase_lt_of_mem (mem_univ i)) (by simpa using hk)
    have hub : (fun j : b => u j) ∈ stdSimplex ℝ b := by
      refine ⟨fun j => hu _, ?_⟩
      rw [sum_coe_sort b u, sum_erase _ hui]
      simp only [u,sum_sub_distrib, ← mul_sum, hs, hw.2, mul_zero, sub_zero]
    have hq' : ∑ j : b, u j • q (x j) = ∑ j, w j • q (x j) := by
      rw [sum_coe_sort b (fun j => u j • q (x j)), sum_erase _ (by rw [hui,zero_smul])]
      simp only [u,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hg,smul_zero,sub_zero]
    have hv' : ∑ j, w j * v (x j) ≤ ∑ j : b, u j * v (x j) := by
      rw [sum_coe_sort b (fun j => u j * v (x j)), sum_erase _ (by rw [hui,zero_mul])]
      simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      linarith [mul_nonpos_of_nonneg_of_nonpos hcn hy]
    obtain ⟨n,hn,r,hr,hl⟩ := ih _ hb (fun j : b => x j) hub le_rfl
    rw [hq'] at hr
    exact ⟨n,hn,r,hr,hv'.trans hl⟩
end Disclosure

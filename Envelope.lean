import Split

open Finset Set
noncomputable section
namespace Disclosure
variable {S A I : Type} [Fintype S] {q : A → S → ℝ} {v : A → ℝ} {p : S → ℝ}

def Small (q : A → S → ℝ) (v : A → ℝ) (p : S → ℝ) : Set ℝ :=
  ⋃ n ∈ Set.Iic (Fintype.card S), Returns q v p n

def value (q : A → S → ℝ) (v : A → ℝ) (p : S → ℝ) := sSup (Small q v p)

theorem feasible (hq : ∀ a, q a ∈ stdSimplex ℝ S) (v : A → ℝ)
    (hp : p ∈ convexHull ℝ (range q)) : (Small q v p).Nonempty := by
  obtain ⟨J,inst,w,z,hw,hs,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hp
  choose x hx using hz
  rw [← funext hx]
  obtain ⟨n,hn,r,hr,_⟩ := compress q v hq x (w := w) ⟨hw,hs⟩
  exact ⟨r,mem_iUnion₂.mpr ⟨n,hn,hr⟩⟩

section
variable [TopologicalSpace A] [CompactSpace A]

omit [Fintype S] in
theorem compactReturns (cq : Continuous q) (cv : Continuous v) (p : S → ℝ) (n : ℕ) :
    IsCompact (Returns q v p n) := by
  let X := (Fin n → ℝ) × (Fin n → A)
  let M : X → S → ℝ := fun t => ∑ i, t.1 i • q (t.2 i)
  let V : X → ℝ := fun t => ∑ i, t.1 i * v (t.2 i)
  have cm : Continuous M := by
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).smul
      (cq.comp ((continuous_apply i).comp continuous_snd))
  have cs : Continuous V := by
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
      (cv.comp ((continuous_apply i).comp continuous_snd))
  have e : Returns q v p n = V '' ((stdSimplex ℝ (Fin n) ×ˢ (univ : Set (Fin n → A))) ∩
      {t | M t = p}) := by
    ext r
    constructor
    · rintro ⟨w,x,hw,hp,hv⟩
      exact ⟨(w,x),⟨⟨hw,Set.mem_univ _⟩,hp⟩,hv⟩
    · rintro ⟨⟨w,x⟩,⟨⟨hw,_⟩,hp⟩,hv⟩
      exact ⟨w,x,hw,hp,hv⟩
  rw [e]
  exact (((isCompact_stdSimplex ℝ _).prod isCompact_univ).inter_right
    (isClosed_eq cm continuous_const)).image cs

theorem maximum (hq : ∀ a, q a ∈ stdSimplex ℝ S) (cq : Continuous q) (cv : Continuous v)
    (hp : p ∈ convexHull ℝ (range q)) : IsGreatest (Small q v p) (value q v p) := by
  have hc : IsCompact (Small q v p) := (Set.finite_Iic _).isCompact_biUnion
    (fun n _ => compactReturns cq cv p n)
  exact ⟨hc.sSup_mem (feasible hq v hp), fun _ h => le_csSup hc.bddAbove h⟩

theorem upper (hq : ∀ a, q a ∈ stdSimplex ℝ S) (cq : Continuous q) (cv : Continuous v)
    [Fintype I] {w : I → ℝ} (x : I → A) (hw : w ∈ stdSimplex ℝ I) :
    ∑ i, w i * v (x i) ≤ value q v (∑ i, w i • q (x i)) := by
  have hp := mem_convexHull_of_exists_fintype (s := range q) w (fun i => q (x i))
    hw.1 hw.2 (fun i => mem_range_self _) rfl
  obtain ⟨n,hn,r,hr,hl⟩ := compress q v hq x hw
  exact hl.trans ((maximum hq cq cv hp).2 (mem_iUnion₂.mpr ⟨n,hn,hr⟩))

theorem optimum (hq : ∀ a, q a ∈ stdSimplex ℝ S) (cq : Continuous q) (cv : Continuous v)
    (hp : p ∈ convexHull ℝ (range q)) :
    ∃ n ≤ Fintype.card S, ∃ (w : Fin n → ℝ) (x : Fin n → A),
      w ∈ stdSimplex ℝ (Fin n) ∧ Experiment p w (q ∘ x) ∧
        ∑ i, w i * v (x i) = value q v p := by
  obtain ⟨n,hn,w,x,hw,hm,hv⟩ := mem_iUnion₂.mp (maximum hq cq cv hp).1
  have hp' := convexHull_min (Set.range_subset_iff.mpr hq) (convex_stdSimplex ℝ S) hp
  exact ⟨n,hn,w,x,hw,(splitting hp' hw (fun i => hq (x i))).mp hm,hv⟩

theorem experimentBound (hq : ∀ a, q a ∈ stdSimplex ℝ S) (cq : Continuous q) (cv : Continuous v)
    (hp : p ∈ stdSimplex ℝ S) [Fintype I] {w : I → ℝ} (x : I → A) (hw : w ∈ stdSimplex ℝ I)
    (he : Experiment p w (q ∘ x)) : ∑ i, w i * v (x i) ≤ value q v p := by
  rw [← (splitting hp hw (fun i => hq (x i))).mpr he]
  exact upper hq cq cv x hw

theorem envelope (hq : ∀ a, q a ∈ stdSimplex ℝ S) (cq : Continuous q) (cv : Continuous v) :
    ConcaveOn ℝ (convexHull ℝ (range q)) (value q v) ∧
    (∀ a, v a ≤ value q v (q a)) ∧
    ∀ f : (S → ℝ) → ℝ, ConcaveOn ℝ (convexHull ℝ (range q)) f →
      (∀ a, v a ≤ f (q a)) → ∀ p ∈ convexHull ℝ (range q), value q v p ≤ f p := by
  refine ⟨⟨convex_convexHull _ _,?_⟩,?_,?_⟩
  · intro p hp r hr a b ha hb hab
    obtain ⟨m,_,w,x,hw,hx,hwx⟩ := mem_iUnion₂.mp (maximum hq cq cv hp).1
    obtain ⟨n,_,u,y,hu,hy,huy⟩ := mem_iUnion₂.mp (maximum hq cq cv hr).1
    let t : Fin m ⊕ Fin n → ℝ := Sum.elim (fun i => a * w i) (fun j => b * u j)
    have ht : t ∈ stdSimplex ℝ (Fin m ⊕ Fin n) := by
      constructor
      · rintro (i|j)
        · exact mul_nonneg ha (hw.1 i)
        · exact mul_nonneg hb (hu.1 j)
      · simp [t,Fintype.sum_sum_type, ← Finset.mul_sum, hw.2, hu.2,hab]
    have h := upper hq cq cv (Sum.elim x y) ht
    simp only [t,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,← Finset.mul_sum,
      mul_smul,← Finset.smul_sum,hx,hy,hwx,huy] at h
    exact h
  · intro a
    have h := upper hq cq cv (fun _ : Unit => a) (w := fun _ => 1) ⟨by simp,by simp⟩
    simpa using h
  · intro f hf hmaj p hp
    obtain ⟨n,_,w,x,hw,hm,hv⟩ := mem_iUnion₂.mp (maximum hq cq cv hp).1
    have h := hf.le_map_sum (p := fun i => q (x i)) (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ _ (mem_range_self _))
    rw [hm] at h
    rw [← hv]
    exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmaj (x i)) (hw.1 i)) h
end
end Disclosure

namespace Disclosure
open Finset
variable {S I : Type} [Fintype S] [Fintype I] [DecidableEq S]

noncomputable def pureBelief (s t : S) : ℝ := if s = t then 1 else 0

theorem pureMenu (s : S) : pureBelief s ∈ stdSimplex ℝ S := by
  exact ⟨fun t => by unfold pureBelief; split <;> norm_num, by simp [pureBelief]⟩

theorem sharpCard {p : S → ℝ} (hp : ∀ s, 0 < p s)
    (w : I → ℝ) (x : I → S) (hm : ∑ i, w i • pureBelief (x i) = p) :
    Fintype.card S ≤ Fintype.card I := by
  apply Fintype.card_le_of_surjective x
  intro s
  by_contra hn
  have h : ∀ i, x i ≠ s := fun i hi => hn ⟨i,hi⟩
  have hz := congrFun hm s
  simp [sum_apply,pureBelief,h] at hz
  exact (hp s).ne hz
end Disclosure

namespace Disclosure
open Set Finset
variable {A S : Type} [Fintype S]

theorem discreteKG [Finite A] {q : A → S → ℝ} {v : A → ℝ} {p : S → ℝ}
    (hq : ∀ a, q a ∈ stdSimplex ℝ S) (hp : p ∈ convexHull ℝ (range q)) :
    (∃ n ≤ Fintype.card S, ∃ (w : Fin n → ℝ) (x : Fin n → A),
      w ∈ stdSimplex ℝ (Fin n) ∧ Experiment p w (q ∘ x) ∧
      ∑ i, w i * v (x i) = value q v p) ∧
    (∀ (J : Type) [Fintype J] (w : J → ℝ) (x : J → A), w ∈ stdSimplex ℝ J →
      Experiment p w (q ∘ x) → ∑ i, w i * v (x i) ≤ value q v p) ∧
    ConcaveOn ℝ (convexHull ℝ (range q)) (value q v) ∧
    (∀ a, v a ≤ value q v (q a)) ∧
    ∀ f : (S → ℝ) → ℝ, ConcaveOn ℝ (convexHull ℝ (range q)) f →
      (∀ a, v a ≤ f (q a)) → ∀ r ∈ convexHull ℝ (range q), value q v r ≤ f r := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  have cq : Continuous q := continuous_of_discreteTopology
  have cv : Continuous v := continuous_of_discreteTopology
  have hp' := convexHull_min (Set.range_subset_iff.mpr hq) (convex_stdSimplex ℝ S) hp
  exact ⟨optimum hq cq cv hp, fun _ _ _ x hw he => experimentBound hq cq cv hp' x hw he,
    envelope hq cq cv⟩
end Disclosure

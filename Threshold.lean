import Split

open Finset
noncomputable section
namespace Disclosure

variable {I : Type} [Fintype I] {w z : I → ℝ} {p k a b t c d : ℝ}

structure Plan (p : ℝ) (w z : I → ℝ) : Prop where
  mass : w ∈ stdSimplex ℝ I
  post : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1
  mean : ∑ i, w i * z i = p

def binary (x : ℝ) (s : Bool) := if s then x else 1 - x

theorem binaryLaw (hx : p ∈ Set.Icc (0 : ℝ) 1) : binary p ∈ stdSimplex ℝ Bool := by
  constructor
  · intro s
    cases s <;> simp [binary,hx.1,hx.2]
  · simp [binary]

theorem implementation (hp : p ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ stdSimplex ℝ I)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    Plan p w z ↔ Experiment (binary p) w (binary ∘ z) := by
  rw [← splitting (q := binary ∘ z) (binaryLaw hp) hw (fun i => binaryLaw (hz i))]
  constructor
  · intro h
    funext s
    cases s <;> simp [sum_apply,binary,mul_sub,sum_sub_distrib,hw.2,h.mean]
  · intro h
    exact ⟨hw,hz,by simpa [sum_apply,binary] using congrFun h true⟩

def act (k x : ℝ) : ℝ := if k ≤ x then 1 else 0
def takeup (k : ℝ) (w z : I → ℝ) := ∑ i, w i * act k (z i)
def good (k : ℝ) (w z : I → ℝ) := ∑ i, w i * act k (z i) * z i

def Achievable (p k a b : ℝ) : Prop :=
  ∃ w z : Bool → ℝ, Plan p w z ∧ takeup k w z = a ∧ good k w z = b

theorem bounds (h : Plan p w z) (k : ℝ) :
    0 ≤ takeup k w z ∧ takeup k w z ≤ 1 ∧ k * takeup k w z ≤ good k w z ∧
      good k w z ≤ min (takeup k w z) p := by
  have pos (i : I) : 0 ≤ w i * act k (z i) := by
    unfold act
    split <;> simp [h.mass.1 i]
  have cap (i : I) : w i * act k (z i) ≤ w i := by
    unfold act
    split <;> simp [h.mass.1 i]
  refine ⟨sum_nonneg (fun i _ => pos i), (sum_le_sum (fun i _ => cap i)).trans_eq h.mass.2,
    ?_, le_min ?_ ?_⟩
  · unfold takeup good
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : k ≤ z i
    · rw [mul_comm k]
      exact mul_le_mul_of_nonneg_left hi (pos i)
    · simp [act,hi]
  · exact sum_le_sum fun i _ => mul_le_of_le_one_right (pos i) (h.post i).2
  · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cap i) (h.post i).1).trans_eq h.mean

theorem pool (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℝ) :
    Achievable p k (act k p) (act k p * p) := by
  refine ⟨fun i => if i then 1 else 0, fun _ => p,
    ⟨⟨?_,?_⟩,fun _ => hp,?_⟩,?_,?_⟩
  · intro i
    cases i <;> norm_num
  all_goals simp [takeup,good]

theorem region (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : p < k) (hk1 : k ≤ 1) :
    Achievable p k a b ↔ 0 ≤ a ∧ k * a ≤ b ∧ b ≤ min a p := by
  constructor
  · rintro ⟨w,z,h,rfl,rfl⟩
    obtain ⟨h₁,_,h₂,h₃⟩ := bounds h k
    exact ⟨h₁,h₂,h₃⟩
  rintro ⟨ha,hb,hc⟩
  obtain ⟨hba,hbp⟩ := le_min_iff.mp hc
  rcases ha.eq_or_lt with ha0|ha0
  · subst a
    have he : b = 0 := by linarith
    simpa [act,not_le.mpr hk,he] using pool hp k
  have hk0 := hp.1.trans_lt hk
  have ha1 : a < 1 := by
    apply lt_of_mul_lt_mul_left _ hk0.le
    linarith
  have hna := sub_pos.mpr ha1
  have ht := (le_div_iff₀ ha0).mpr hb
  have hf : (p-b)/(1-a) < k := (div_lt_iff₀ hna).mpr (by linarith)
  refine ⟨fun i => if i then a else 1-a, fun i => if i then b/a else (p-b)/(1-a),
    ⟨⟨?_,?_⟩,?_,?_⟩,?_,?_⟩
  · rintro (_|_) <;> simp [ha,ha1.le]
  · simp
  · rintro (_|_)
    · exact ⟨div_nonneg (sub_nonneg.mpr hbp) hna.le,hf.le.trans hk1⟩
    · exact ⟨hk0.le.trans ht,(div_le_iff₀ ha0).mpr (by linarith)⟩
  all_goals simp [takeup,good,act,ht,not_le.mpr hf,
    mul_div_cancel₀ _ ha0.ne',mul_div_cancel₀ _ hna.ne']

def best (p k : ℝ) := min 1 (p/k)

theorem threshold (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : 0 < k) (hk1 : k ≤ 1) :
    Achievable p k (best p k) p ∧
    (∀ (J : Type) [Fintype J] (u x : J → ℝ), Plan p u x →
      takeup k u x ≤ best p k ∧ (takeup k u x = best p k → good k u x = p)) ∧
    best p k - act k p = if p < k then p/k else 0 := by
  have he : k * best p k ≤ p := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (min_le_right _ _)
  refine ⟨?_,?_,?_⟩
  · by_cases h : p < k
    · exact (region hp h hk1).mpr ⟨le_min zero_le_one (div_nonneg hp.1 hk.le),he,
        le_min (le_min hp.2 ((le_div_iff₀ hk).mpr (mul_le_of_le_one_right hp.1 hk1))) le_rfl⟩
    · have hu : 1 ≤ p/k := (le_div_iff₀ hk).mpr (by linarith)
      simpa [best,min_eq_left hu,act,le_of_not_gt h] using pool hp k
  · intro J _ u x hx
    obtain ⟨_,h1,h2,h3⟩ := bounds hx k
    have h4 := h3.trans (min_le_right _ _)
    refine ⟨le_min h1 ((le_div_iff₀ hk).mpr (by linarith)),fun ho => ?_⟩
    rcases le_total (p/k) 1 with h|h
    · rw [ho,best,min_eq_right h,mul_div_cancel₀ _ hk.ne'] at h2
      exact h4.antisymm h2
    · rw [best,min_eq_left h] at ho
      have hz : ∑ i, (u i - u i * act k (x i)) = 0 := by
        rw [sum_sub_distrib,hx.mass.2,← takeup,ho,sub_self]
      have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ => show 0 ≤ u i - u i * act k (x i)
        from by unfold act; split <;> simp [hx.mass.1 i])).mp hz
      rw [← hx.mean]
      exact sum_congr rfl fun i hi => by rw [← sub_eq_zero.mp (hzero i hi)]
  · by_cases h : p < k
    · have hu : p/k ≤ 1 := (div_le_iff₀ hk).mpr (by linarith)
      simp [best,act,h,not_le.mpr h,min_eq_right hu]
    · have hu : 1 ≤ p/k := (le_div_iff₀ hk).mpr (by linarith)
      simp [best,act,h,le_of_not_gt h,min_eq_left hu]

end Disclosure

open Finset
namespace Disclosure
variable {I : Type} [Fintype I] {w z : I → ℝ} {p k : ℝ}

theorem cheapTalk (h : Plan p w z)
    (hic : ∀ i j, 0 < w i → act k (z j) ≤ act k (z i)) :
    takeup k w z = act k p := by
  by_cases ha : ∃ j, k ≤ z j
  · obtain ⟨j,hj⟩ := ha
    have h1 : takeup k w z = 1 := by
      rw [← h.mass.2]
      apply sum_congr rfl
      intro i _
      rcases (h.mass.1 i).eq_or_lt with hi|hi
      · rw [← hi,zero_mul]
      · have hh := hic i j hi
        by_cases he : k ≤ z i
        · simp [act,he]
        · norm_num [act,he,hj] at hh
    obtain ⟨_,_,hl,hu⟩ := bounds h k
    rw [h1,mul_one] at hl
    simp [h1,act,hl.trans (hu.trans (min_le_right _ _))]
  · push Not at ha
    have he : p < k := by
      have hew : ∃ j ∈ univ, 0 < w j := by
        by_contra! hn
        have he := sum_nonpos hn
        rw [h.mass.2] at he
        norm_num at he
      obtain ⟨j,hj,hpos⟩ := hew
      calc
        _ = ∑ i, w i * z i := h.mean.symm
        _ < ∑ i, w i * k := sum_lt_sum
          (fun i _ => mul_le_mul_of_nonneg_left (ha i).le (h.mass.1 i))
          ⟨j,hj,mul_lt_mul_of_pos_left (ha j) hpos⟩
        _ = k := by rw [← sum_mul,h.mass.2,one_mul]
    simp [takeup,act,not_le.mpr he,fun i => not_le.mpr (ha i)]

theorem ban (h : Plan p w z) (hk : 1 < k) : takeup k w z = 0 ∧ good k w z = 0 := by
  simp [takeup,good,act,fun i => not_le.mpr ((h.post i).2.trans_lt hk)]

end Disclosure

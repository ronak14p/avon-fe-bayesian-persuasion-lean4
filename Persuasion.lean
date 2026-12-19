import Envelope
import Threshold

noncomputable section
namespace Disclosure

variable {I : Type} [Fintype I] {w z : I → ℝ} {p k t a b l r c u : ℝ}

def surplus (t a b : ℝ) := b - t*a

theorem invariant (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (h : Plan p w z) (ho : takeup t w z = best p t) :
    surplus t (takeup t w z) (good t w z) = max 0 (p-t) := by
  have he := ((threshold hp ht ht1).2.1 I w z h).2 ho
  rw [surplus,he,ho,best]
  rcases le_total p t with hpt|hpt
  · rw [min_eq_right ((div_le_iff₀ ht).mpr (by linarith)),mul_div_cancel₀ _ ht.ne',
        sub_self,max_eq_left (by linarith)]
  · rw [min_eq_left ((le_div_iff₀ ht).mpr (by linarith)),mul_one,max_eq_right (by linarith)]

theorem signs (hp : 0 < p) (hk : p < k) (t : ℝ) :
    (surplus t (best p k) p < 0 ↔ k < t) ∧
    (surplus t (best p k) p = 0 ↔ k = t) ∧
    (0 < surplus t (best p k) p ↔ t < k) := by
  have hk0 := hp.trans hk
  have he : surplus t (best p k) p = (k-t)*(p/k) := by
    rw [surplus,best,min_eq_right ((div_le_iff₀ hk0).mpr (by linarith)),sub_mul,
      mul_div_cancel₀ _ hk0.ne']
  have h := div_pos hp hk0
  rw [he]
  refine ⟨?_,?_⟩
  · simpa using (mul_lt_mul_iff_left₀ h (b := k-t) (c := 0))
  · simp [ mul_pos_iff_of_pos_right h, h.ne', sub_eq_zero]

theorem safetyCost (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : p < k) (hk1 : k ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (hc : a ≤ p/k) :
    (∃ b, Achievable p k a b ∧ 0 ≤ surplus t a b) ↔ a ≤ p/t := by
  have hk0 := hp.1.trans_lt hk
  rw [le_div_iff₀ ht]
  constructor
  · rintro ⟨b,h,hb⟩
    have hbp := ((region hp hk hk1).mp h).2.2.trans (min_le_right _ _)
    unfold surplus at hb
    linarith
  · intro h
    have hka := (le_div_iff₀ hk0).mp hc
    exact ⟨min a p,(region hp hk hk1).mpr ⟨ha,le_min
      (mul_le_of_le_one_left ha hk1) (by linarith),le_rfl⟩,
      sub_nonneg.mpr (le_min (mul_le_of_le_one_left ha ht1) (by linarith))⟩

def skeptical (p t u : ℝ) := p + (t-p)/u

theorem effective (hu : 0 < u) (p t x : ℝ) :
    t ≤ (1-u)*p + u*x ↔ skeptical p t u ≤ x := by
  rw [skeptical,add_comm p,← le_sub_iff_add_le,div_le_iff₀ hu]
  constructor <;> intro h <;> linarith

theorem skepticismLoss (hp : 0 ≤ p) (ht : p < t) (hu : 0 < u) (hu1 : u ≤ 1)
    :
    t ≤ skeptical p t u ∧
    best p t - best p (skeptical p t u) =
      p*(t-p)*(1-u)/(t*(u*p+t-p)) := by
  have htk : t ≤ skeptical p t u := by
    rw [skeptical,add_comm,← sub_le_iff_le_add,le_div_iff₀ hu]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht.le) hu1
  have ht0 := hp.trans_lt ht
  have hk0 := ht0.trans_le htk
  have hd : 0 < u*p+t-p := by linarith [mul_nonneg hu.le hp]
  refine ⟨htk,?_⟩
  rw [best,best,min_eq_right ((div_le_iff₀ ht0).mpr (by linarith)),
    min_eq_right ((div_le_iff₀ hk0).mpr (by linarith))]
  have he : skeptical p t u = (u*p+t-p)/u := by unfold skeptical; field_simp; ring
  rw [he,div_div_eq_mul_div]
  apply (eq_div_iff (mul_pos ht0 hd).ne').mpr
  rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ ht0.ne',mul_comm t, ← mul_assoc,div_mul_cancel₀ _ hd.ne']
  ring

def robust (l t r a b : ℝ) := ∀ d ∈ Set.Icc l 1, r ≤ d * surplus t a b
def cap (p k t l r : ℝ) := min (p/k) ((p-r/l)/t)

theorem worst (hl : 0 < l) (hl1 : l ≤ 1) (hr : 0 ≤ r) :
    robust l t r a b ↔ r ≤ l * surplus t a b := by
  refine ⟨fun h => h l ⟨le_rfl,hl1⟩,fun h d hd => ?_⟩
  have hs : 0 ≤ surplus t a b := nonneg_of_mul_nonneg_right (hr.trans h) hl
  exact h.trans (mul_le_mul_of_nonneg_right hd.1 hs)

theorem ceiling (h : Plan p w z) (ht1 : t ≤ 1) (ht : 0 ≤ t) (hl : 0 < l) (hl1 : l ≤ 1)
    (hr : robust l t r (takeup k w z) (good k w z)) :
    r ≤ l*((1-t)*p) := by
  have he := (bounds h k).2.2.2
  obtain ⟨ha,hb⟩ := le_min_iff.mp he
  apply (hr l ⟨le_rfl,hl1⟩).trans
  apply mul_le_mul_of_nonneg_left _ hl.le
  unfold surplus
  linarith [mul_le_mul_of_nonneg_left ha ht,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht1)]

theorem robustUpper (h : Plan p w z) (hk : 0 < k) (ht : 0 < t) (hl : 0 < l) (hl1 : l ≤ 1)
    (hr : robust l t r (takeup k w z) (good k w z)) :
    takeup k w z ≤ cap p k t l r := by
  obtain ⟨_,_,ha,hb⟩ := bounds h k
  have hbp := hb.trans (min_le_right _ _)
  have hc := (div_le_iff₀ hl).mpr (show r ≤ surplus t (takeup k w z) (good k w z) * l by
    rw [mul_comm]; exact hr l ⟨le_rfl,hl1⟩)
  unfold surplus at hc
  exact le_min ((le_div_iff₀ hk).mpr (by linarith)) ((le_div_iff₀ ht).mpr (by linarith))

theorem robustOptimal (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : p < k) (hk1 : k ≤ 1)
    (ht : 0 < t) (hl : 0 < l) (hl1 : l ≤ 1) (hr : 0 ≤ r) (hf : r ≤ l*((1-t)*p)) :
    Achievable p k (cap p k t l r) p ∧ robust l t r (cap p k t l r) p := by
  have hk0 := hp.1.trans_lt hk
  have hpc : p ≤ cap p k t l r := by
    have h := (div_le_iff₀ hl).mpr (show r ≤ (1-t)*p*l by linarith)
    exact le_min ((le_div_iff₀ hk0).mpr (mul_le_of_le_one_right hp.1 hk1))
      ((le_div_iff₀ ht).mpr (by linarith))
  have ha := (le_div_iff₀ hk0).mp (show cap p k t l r ≤ p/k from min_le_left _ _)
  have hb := (le_div_iff₀ ht).mp (show cap p k t l r ≤ (p-r/l)/t from min_le_right _ _)
  refine ⟨(region hp hk hk1).mpr ⟨hp.1.trans hpc,by linarith,le_min hpc le_rfl⟩,
    (worst hl hl1 hr).mpr ?_⟩
  rw [mul_comm,← div_le_iff₀ hl,surplus]
  linarith

theorem freeFloor (ht : 0 < t) (hl : 0 < l) (p k r : ℝ) :
    cap p k t l r = p/k ↔ r ≤ l*(p-t*(p/k)) := by
  rw [cap,min_eq_left_iff,le_div_iff₀ ht,mul_comm l,← div_le_iff₀ hl]
  constructor <;> intro h <;> linarith

theorem netGuarantee (ha : 0 ≤ a) (hl1 : l ≤ 1) (c : ℝ) :
    IsLeast ((fun d => d*a-c) '' Set.Icc l 1) (l*a-c) := by
  refine ⟨⟨l,⟨le_rfl,hl1⟩,rfl⟩,?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hd.1 ha) c

theorem loss (p k : ℝ) (ht : 0 < t) (hl : 0 < l) (r c : ℝ) :
    p/k - (l * cap p k t l r - c) =
    (1-l)*(p/k) + c + max 0 ((r-l*(p-t*(p/k)))/t) := by
  rcases le_total (p/k) ((p-r/l)/t) with h|h
  · have hf := (freeFloor ht hl p k r).mp (min_eq_left h)
    rw [cap,min_eq_left h,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) ht.le)]
    ring
  · have he := (div_le_iff₀ ht).mp h
    have hh : l*(p-t*(p/k)) ≤ r := by
      rw [mul_comm,← le_div_iff₀ hl]
      linarith
    rw [cap,min_eq_right h,max_eq_right (div_nonneg (sub_nonneg.mpr hh) ht.le)]
    rw [sub_div p]
    field_simp
    ring
end Disclosure

namespace Disclosure
variable {p k t l r : ℝ}

theorem frontier (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : p < k) (hk1 : k ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) (hr : 0 ≤ r) (c : ℝ) :
    r ≤ l*((1-t)*p) ↔ IsGreatest
      {y | ∃ a b, Achievable p k a b ∧ robust l t r a b ∧
        IsLeast ((fun d => d*a-c) '' Set.Icc l 1) y} (l * cap p k t l r - c) := by
  constructor
  · intro hf
    obtain ⟨ha,hb⟩ := robustOptimal hp hk hk1 ht hl hl1 hr hf
    refine ⟨⟨_,_,ha,hb,netGuarantee ((region hp hk hk1).mp ha).1 hl1 c⟩,?_⟩
    rintro y ⟨a,b,⟨w,z,h,rfl,rfl⟩,hrob,hy⟩
    exact (hy.2 ⟨l,⟨le_rfl,hl1⟩,rfl⟩).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (robustUpper h (hp.1.trans_lt hk) ht hl hl1 hrob) hl.le) c)
  · intro h
    obtain ⟨a,b,⟨w,z,hw,rfl,rfl⟩,hrob,_⟩ := h.1
    exact ceiling hw ht1 ht.le hl hl1 hrob
end Disclosure

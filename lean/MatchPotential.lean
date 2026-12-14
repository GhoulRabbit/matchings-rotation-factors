import MatchWalk
import MatchSeparate
import MatchSchedule
import MatchMoment
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! On a finite set of regular vertices one can prescribe the directed
increments of a single height. We spend the negative part of a test on
a cylinder missing all these vertices. -/
variable {I : Type*} {c : I → Plan}

theorem high_safe {w : List Space} (h : ∀ x ∈ w, Regular c x) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ w, x ∉ danger n := by
  apply eventually_atTop.mp
  apply eventually_list (p := fun n x => x ∉ danger n)
  intro x hx
  obtain ⟨m,hm⟩ := safe_iff.mp (h x hx).good.1
  filter_upwards [eventually_ge_atTop m] with n hn
  exact fun e => hm (danger_mono hn e)

theorem gradient {n : ℕ} {x : Space} (b : Letter I) (hx : Good c x)
    (h0 : x ∉ danger n) (h1 : move c b x ∉ danger n) (hs : (c b.1 n).1 = false) :
    H n (move c b x) - H n x = sgn b.2 * Task.cost (c b.1 n).2 (initial c b x) := by
  rcases b with ⟨i, _|_⟩
  · have hg := delta_good (c i) h1
    have hi : (forth (c i)).limit (move c (i,false) x) = x := hx.2 (i,false)
    change (c i n).1 = false at hs
    unfold delta at hg
    rw [hi,hs] at hg
    change H n (move c (i,false) x) - H n x =
      sgn false * Task.cost (c i n).2 (move c (i,false) x)
    rw [← hg]
    simp only [sgn, Bool.false_eq_true, if_false]
    ring
  · have hg := delta_good (c i) h0
    change (c i n).1 = false at hs
    unfold delta at hg
    rw [hs] at hg
    change H n ((forth (c i)).limit x) - H n x = sgn true * Task.cost (c i n).2 x
    rw [← hg]
    simp [sgn,sub_eq_add_neg]

theorem initial_mem {x : Space} {b : Letter I} {w : List Space}
    (h : x ∈ w) (h' : move c b x ∈ w) : initial c b x ∈ w := by
  unfold initial
  split <;> assumption

theorem sgn_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

theorem potential (hc : Universal c) (a : Letter I) {x : Space} {w : List Space}
    (hw : ∀ z ∈ w, Regular c z) (hx : x ∈ w) (hy : move c a x ∈ w) :
    ∃ V : Space → ℝ, V x < V (move c a x) ∧
      ∀ z ∈ w, ∀ b, move c b z ∈ w → (z = move c a x → b ≠ revL a) →
        V z ≤ V (move c b z) := by
  obtain ⟨N,hN⟩ := high_safe hw
  obtain ⟨t,ht,hzero⟩ := separate (initial c a x) w
  obtain ⟨n,hn,hs,hcost,hother⟩ := hc a.1 false t N
  have hg {z} (hz : z ∈ w) {b : Letter I} (he : move c b z ∈ w) :=
    gradient b (hw z hz).good (hN n hn z hz) (hN n hn _ he) (hs b.1)
  refine ⟨fun z => sgn a.2 * H n z, ?_, ?_⟩
  · apply sub_pos.mp
    rw [← mul_sub,hg hx hy,hcost,ht,mul_one,sgn_sq]
    exact zero_lt_one
  · intro z hz b hb hrev
    apply sub_nonneg.mp
    rw [← mul_sub,hg hz hb]
    by_cases hi : b.1 = a.1
    · rw [hi,hcost]
      by_cases he : initial c b z = initial c a x
      · have eq : b = a := by
          by_contra hne
          have hba : b = revL a := by
            have h₂ : b.2 ≠ a.2 := fun e => hne (Prod.ext hi e)
            exact Prod.ext hi (show b.2 = !a.2 by
              cases eb : b.2 <;> cases ea : a.2 <;> simp_all only [ne_eq, not_true_eq_false,
                Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false])
          subst b
          exact hrev (reverse_source a (hw z hz).good he) rfl
        rw [he,eq,ht,mul_one,sgn_sq]
        exact zero_le_one
      · rw [hzero _ (initial_mem hz hb) he]
        simp
    · rw [hother _ hi]
      simp

end Matching

#print axioms Matching.high_safe
#print axioms Matching.gradient
#print axioms Matching.initial_mem
#print axioms Matching.sgn_sq
#print axioms Matching.potential

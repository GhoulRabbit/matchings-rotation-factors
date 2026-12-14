import MatchSpace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-!
Odd cycle in the order v_0,w_0,...,v_{k-1},w_{k-1},q.
p i is the number of external matches at v_i.
c 0 is the edge q v_0, c (i+1) comes out of w_i and d i goes into w_i.
The last c edge goes into q. Values outside the cycle are set to zero.
-/

structure Inside where
  c : ℕ → ℕ
  d : ℕ → ℕ

structure Cycle (k : ℕ) (p : ℕ → ℕ) (e : Inside) : Prop where
  port : ∀ i < k, e.c i + e.d i + p i = 1
  gap : ∀ i < k, e.d i + e.c (i+1) = 1
  last : e.c k + e.c 0 = 1
  past : ∀ i, k ≤ i → e.d i = 0 ∧ e.c (i+1) = 0

def OnePort (k : ℕ) (p : ℕ → ℕ) := ∃ r < k, ∀ i < k, p i = if i = r then 1 else 0

variable {k : ℕ} {p : ℕ → ℕ} {e e' : Inside}

theorem Cycle.ascend (h : Cycle k p e) {i} (hi : i < k) :
    e.c (i+1) = p i + e.c i := by
  have ha := h.port _ hi
  have hb := h.gap _ hi
  omega

theorem Cycle.ordered (h : Cycle k p e) {i j} (hij : i ≤ j) (hj : j ≤ k) :
    e.c i ≤ e.c j := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h' ih =>
    have ha := h.ascend (show j < k by omega)
    have hb := ih (by omega)
    omega

theorem Cycle.ends (h : Cycle k p e) : e.c k = 1 ∧ e.c 0 = 0 := by
  have ha := h.ordered (Nat.zero_le k) le_rfl
  have hb := h.last
  omega

theorem Cycle.required (h : Cycle k p e) : OnePort k p := by
  have hex : ∃ t, t ≤ k ∧ e.c t = 1 := ⟨k,le_rfl,h.ends.1⟩
  let t := Nat.find hex
  obtain ⟨ht,het⟩ : t ≤ k ∧ e.c t = 1 := Nat.find_spec hex
  have h0 := h.ends.2
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun he => by rw [he] at het; omega
  have H (i : ℕ) (hi : i ≤ k) : e.c i = if i < t then 0 else 1 := by
    split
    next hil =>
      have ha : ¬(i ≤ k ∧ e.c i = 1) := Nat.find_min hex hil
      have hb := h.ordered hi le_rfl
      have hc := h.ends.1
      omega
    next hil =>
      have ha := h.ordered (le_of_not_gt hil) hi
      have hb := h.ordered hi le_rfl
      have hc := h.ends.1
      omega
  refine ⟨t-1,by omega,fun i hi => ?_⟩
  have he := h.ascend hi
  rw [H i hi.le, H (i+1) hi] at he
  split_ifs at he ⊢ <;> omega

theorem Cycle.unique (h : Cycle k p e) (h' : Cycle k p e') : e = e' := by
  have he (i : ℕ) : e.c i = e'.c i := by
    induction i with
    | zero => rw [h.ends.2,h'.ends.2]
    | succ i ih =>
      by_cases ha : i < k
      · have hx := h.ascend ha
        have hy := h'.ascend ha
        omega
      · rw [(h.past i (le_of_not_gt ha)).2,(h'.past i (le_of_not_gt ha)).2]
  have hd (i : ℕ) : e.d i = e'.d i := by
    by_cases ha : i < k
    · have hx := h.gap _ ha
      have hy := h'.gap _ ha
      rw [he] at hx
      omega
    · rw [(h.past i (le_of_not_gt ha)).1,(h'.past i (le_of_not_gt ha)).1]
  have hc := funext he
  have hb := funext hd
  cases e
  cases e'
  congr

theorem odd_cycle (k : ℕ) (p : ℕ → ℕ) : (∃! e, Cycle k p e) ↔ OnePort k p := by
  constructor
  · rintro ⟨e,he,_⟩
    exact he.required
  · rintro ⟨r,hr,hp⟩
    let e : Inside := ⟨fun i => if r < i ∧ i ≤ k then 1 else 0,fun i => if i < r then 1 else 0⟩
    have he : Cycle k p e := by
      constructor
      · intro i hi
        rw [hp i hi]
        unfold e
        dsimp
        split_ifs <;> omega
      · intro i hi
        unfold e
        dsimp
        split_ifs <;> omega
      · simp [e,hr]
      · intro i hi
        simp [e,not_lt_of_ge (hr.le.trans hi),not_le_of_gt (by omega : k < i+1)]
    exact ⟨e,he,fun _ h' => h'.unique he⟩

end Matching

#print axioms Matching.Cycle.ascend
#print axioms Matching.Cycle.ordered
#print axioms Matching.Cycle.ends
#print axioms Matching.Cycle.required
#print axioms Matching.Cycle.unique
#print axioms Matching.odd_cycle

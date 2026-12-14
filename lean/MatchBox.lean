import MatchPrefix
import MatchTurn
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-- A permutation of the two prefix columns, realized on the ambient space. -/
def put {k n : ℕ} (x : Space) (a : Front k × Digit n) : Space :=
  Function.update (replaceBlock a.1 x) n a.2

theorem put_front {k n : ℕ} (x : Space) (a : Front k × Digit n) (h : k ≤ n) :
    front k (put x a) = a.1 := by rw [put,update_early _ _ h, front_replace]

@[simp] theorem put_at {k n : ℕ} (x : Space) (a : Front k × Digit n) :
    put x a n = a.2 := by simp [put]

theorem put_cancel {k n : ℕ} (x : Space) (a : Front k × Digit n) (h : k ≤ n) :
    put (put x a) (front k x,x n) = x := by
  simp only [put, replace_update _ _ _ h,restore,Function.update_idem,Function.update_eq_self]

theorem put_res {m k n : ℕ} {x y : Space} (a : Front k × Digit n)
    (e : front m x = front m y) : front m (put x a) = front m (put y a) :=
  update_res a.2 (replace_res a.1 e)

theorem put_far {k n i : ℕ} (x : Space) (a : Front k × Digit n)
    (h : k ≤ n) (hi : n < i) : put x a i = x i := by
  rw [put,Function.update_of_ne hi.ne',replace_far _ _ (by omega)]

def reflect (n : ℕ) (x : Space) := Function.update x n (x n).rev

@[simp] theorem reflect_at (n : ℕ) (x : Space) : reflect n x n = (x n).rev := by
  simp [reflect]

@[simp] theorem reflect_twice (n : ℕ) (x : Space) : reflect n (reflect n x) = x := by
  simp [reflect]

theorem reflect_res {n m : ℕ} (h : n < m) : Respects m (reflect n) := by
  intro x y e
  unfold reflect
  rw [front_eq.mp e n h]
  exact update_res _ e

theorem reflect_early (n : ℕ) (x : Space) : front n (reflect n x) = front n x :=
  update_early _ _ le_rfl

theorem reflect_late {n i : ℕ} (h : n < i) (x : Space) : reflect n x i = x i :=
  Function.update_of_ne h.ne' _ _

namespace Probe

def box (t : Probe) (n : ℕ) (x : Space) :=
  put x (t.turn (front t.k x) (x n))

theorem box_twice (t : Probe) {n} (h : t.k ≤ n) (x : Space) :
    t.box n (t.box n x) = x := by
  unfold box
  rw [put_front _ _ h,put_at,turn_sq,put_cancel _ _ h]

theorem box_res (t : Probe) {n m : ℕ} (h : t.k ≤ n) (hm : n < m) :
    Respects m (t.box n) := by
  intro x y e
  unfold box
  rw [front_eq.mp e n hm,shorter e (le_trans h hm.le)]
  exact put_res _ e

theorem box_early (t : Probe) (n : ℕ) (x : Space) (h : ¬ wall (x n)) :
    front n (t.box n x) = front n x := by
  unfold box put
  rw [(turn_center t (front t.k x) (x n) h).1,replace_self,update_early _ _ le_rfl]

theorem box_late (t : Probe) {n i} (h : t.k ≤ n) (hi : n < i) (x : Space) :
    t.box n x i = x i := put_far x _ h hi

end Probe

/-- The type of data which can be tested at position n. -/
abbrev Task (n : ℕ) := Option {t : Probe // t.k ≤ n}

namespace Task

def act {n} (t : Task n) : Space → Space :=
  match t with
  | none => reflect n
  | some p => p.val.box n

def cost {n} (t : Task n) : Space → ℝ :=
  match t with
  | none => fun _ => 0
  | some p => p.val.test

theorem act_twice {n} (t : Task n) (x : Space) : act t (act t x) = x := by
  cases t with
  | none => exact reflect_twice n x
  | some p => exact p.val.box_twice p.property x

theorem act_res {n m} (t : Task n) (h : n < m) : Respects m (act t) := by
  cases t with
  | none => exact reflect_res h
  | some p => exact p.val.box_res p.property h

theorem act_early {n} (t : Task n) (x : Space) (h : ¬ wall (x n)) :
    front n (act t x) = front n x := by
  cases t with
  | none => exact reflect_early n x
  | some p => exact p.val.box_early n x h

theorem act_late {n i} (t : Task n) (h : n < i) (x : Space) :
    act t x i = x i := by
  cases t with
  | none => exact reflect_late h x
  | some p => exact p.val.box_late p.property h x

theorem act_bound {n} (t : Task n) (x : Space) :
    |height (act t x n) + height (x n) - cost t x| ≤ 1 := by
  cases t with
  | none => simp [act,cost,height_flip]
  | some p =>
    simp only [act,cost,Probe.box,put_at]
    exact p.val.turn_bound _ _

theorem act_inside {n} (t : Task n) (x : Space) (h : ¬ wall (x n)) :
    height (act t x n) + height (x n) = cost t x := by
  cases t with
  | none => simp [act,cost,height_flip]
  | some p =>
    simp only [act,cost,Probe.box,put_at]
    exact (p.val.turn_center _ _ h).2

theorem cost_flip {n} (t : Task n) (x : Space) : cost t (reflect n x) = cost t x := by
  cases t with
  | none => rfl
  | some p =>
    simp only [cost,Probe.test,shorter (reflect_early n x) p.property]

theorem cost_le {n} (t : Task n) (x : Space) : |cost t x| ≤ 1 := by
  cases t with
  | none => simp [cost]
  | some p => exact p.val.test_le x

theorem cost_meas {n} (t : Task n) : Measurable (cost t) := by
  cases t with
  | none => exact measurable_const
  | some p => exact p.val.test_meas

end Task

end Matching

#print axioms Matching.put_front
#print axioms Matching.put_at
#print axioms Matching.put_cancel
#print axioms Matching.put_res
#print axioms Matching.put_far
#print axioms Matching.reflect_at
#print axioms Matching.reflect_twice
#print axioms Matching.reflect_res
#print axioms Matching.reflect_early
#print axioms Matching.reflect_late
#print axioms Matching.Probe.box_twice
#print axioms Matching.Probe.box_res
#print axioms Matching.Probe.box_early
#print axioms Matching.Probe.box_late
#print axioms Matching.Task.act_twice
#print axioms Matching.Task.act_res
#print axioms Matching.Task.act_early
#print axioms Matching.Task.act_late
#print axioms Matching.Task.act_bound
#print axioms Matching.Task.act_inside
#print axioms Matching.Task.cost_flip
#print axioms Matching.Task.cost_le
#print axioms Matching.Task.cost_meas

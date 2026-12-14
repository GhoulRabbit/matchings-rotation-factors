import MatchSpace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-!
A test consists of two distinct prefix cells.  The reflected box reverses
the digit except for a unit displacement on the cells of the test.
At either boundary it switches cells instead of wrapping around.
-/
structure Probe where
  k : ℕ
  a : Front k
  b : Front k
  ne : a ≠ b

instance : Countable Probe := by
  let f : Probe → Σ k, Front k × Front k := fun t => ⟨t.k, t.a, t.b⟩
  apply Function.Injective.countable (f := f)
  rintro ⟨k,a,b,h⟩ ⟨k',a',b',h'⟩ he
  change Sigma.mk (β := fun k => Front k × Front k) k (a,b) = ⟨k',(a',b')⟩ at he
  cases he
  rfl

namespace Probe

def value (t : Probe) (a : Front t.k) : ℝ :=
  if a = t.a then 1 else if a = t.b then -1 else 0

def test (t : Probe) (x : Space) := t.value (front t.k x)

theorem test_meas (t : Probe) : Measurable t.test :=
  (Measurable.of_discrete (f := t.value)).comp (front_meas t.k)

theorem test_le (t : Probe) (x : Space) : |t.test x| ≤ 1 := by
  unfold test value
  split_ifs <;> norm_num

end Probe

def last (n : ℕ) : Digit n := ⟨side n-1, Nat.sub_lt (side_pos n) (by decide)⟩
def wall {n} (i : Digit n) := i = 0 ∨ i = last n
def height {n} (i : Digit n) : ℝ := (i.val : ℝ) - ((side n : ℝ)-1)/2

theorem height_flip {n} (i : Digit n) : height i.rev = -height i := by
  have e : i.rev.val + i.val + 1 = side n := by
    rw [Fin.val_rev]
    omega
  have v : (i.rev.val : ℝ) + i.val + 1 = side n := by exact_mod_cast e
  unfold height
  linarith

theorem height_le {n} (i : Digit n) : |height i| ≤ side n := by
  have a : (i.val : ℝ) + 1 ≤ side n := by exact_mod_cast i.isLt
  have b : (0 : ℝ) ≤ i.val := by positivity
  unfold height
  rw [abs_le]
  constructor <;> linarith

theorem wall_flip {n} (i : Digit n) : wall i.rev ↔ wall i := by
  simp only [wall,last,Fin.ext_iff,Fin.val_rev,Fin.val_zero]
  omega

theorem flip_zero (n : ℕ) : (0 : Digit n).rev = last n := by
  ext
  simp [last]

theorem flip_last (n : ℕ) : (last n).rev = 0 := by
  rw [← flip_zero, Fin.rev_rev]

def up {n} (i : Digit n) (h : i ≠ 0) : Digit n :=
  ⟨side n - i.val, Nat.sub_lt (side_pos n) (Nat.pos_of_ne_zero (fun e => h (Fin.ext e)))⟩

def down {n} (i : Digit n) (_h : i ≠ last n) : Digit n :=
  ⟨side n - 2 - i.val, by have := side_big n; omega⟩

theorem up_ne {n} (i : Digit n) (h : i ≠ 0) : up i h ≠ 0 := by
  simp only [Ne, Fin.ext_iff,up, Fin.val_zero]
  omega

theorem down_ne {n} (i : Digit n) (h : i ≠ last n) : down i h ≠ last n := by
  have := side_big n
  simp only [Ne, Fin.ext_iff,down,last]
  omega

theorem up_up {n} (i : Digit n) (h : i ≠ 0) : up (up i h) (up_ne i h) = i := by
  apply Fin.ext
  simp only [up]
  omega

theorem down_down {n} (i : Digit n) (h : i ≠ last n) :
    down (down i h) (down_ne i h) = i := by
  apply Fin.ext
  simp only [Ne, Fin.ext_iff, last] at h
  simp only [down]
  omega

theorem up_height {n} (i : Digit n) (h : i ≠ 0) :
    height (up i h) + height i = 1 := by
  have e : (up i h).val + i.val = side n := by simp only [up]; omega
  have v : ((up i h).val : ℝ) + i.val = side n := by exact_mod_cast e
  unfold height
  linarith

theorem down_height {n} (i : Digit n) (h : i ≠ last n) :
    height (down i h) + height i = -1 := by
  have e : (down i h).val + i.val + 2 = side n := by
    simp only [down]
    simp only [Ne,Fin.ext_iff,last] at h
    omega
  have v : ((down i h).val : ℝ) + i.val + 2 = side n := by exact_mod_cast e
  unfold height
  linarith

namespace Probe

def turn (t : Probe) {n : ℕ} (x : Front t.k) (i : Digit n) : Front t.k × Digit n :=
  if x = t.a then
    if h : i = 0 then (t.b,i.rev) else (x, up i h)
  else if x = t.b then
    if h : i = last n then (t.a,i.rev) else (x,down i h)
  else (x,i.rev)

theorem turn_sq (t : Probe) {n : ℕ} (x : Front t.k) (i : Digit n) :
    t.turn (t.turn x i).1 (t.turn x i).2 = (x,i) := by
  by_cases ha : x = t.a
  · subst x
    by_cases h : i = 0
    · subst i; simp [turn,t.ne.symm,flip_zero,flip_last]
    · simp [turn,h,up_ne,up_up]
  by_cases hb : x = t.b
  · subst x
    by_cases h : i = last n
    · subst i; simp [turn,ha,flip_zero,flip_last]
    · simp [turn,ha,h,down_ne,down_down]
  simp [turn,ha,hb]

theorem turn_center (t : Probe) {n : ℕ} (x : Front t.k) (i : Digit n) (h : ¬ wall i) :
    (t.turn x i).1 = x ∧ height (t.turn x i).2 + height i = t.value x := by
  have h0 : i ≠ 0 := fun e => h (.inl e)
  have h1 : i ≠ last n := fun e => h (.inr e)
  by_cases ha : x = t.a
  · simp [turn,ha,h0,value,up_height]
  by_cases hb : x = t.b
  · simp [turn,t.ne.symm,hb,h1,value,down_height]
  simp [turn,ha,hb,value,height_flip]

theorem turn_bound (t : Probe) {n : ℕ} (x : Front t.k) (i : Digit n) :
    |height (t.turn x i).2 + height i - t.value x| ≤ 1 := by
  unfold turn value
  split_ifs <;> simp [height_flip,up_height,down_height]

end Probe

end Matching

#print axioms Matching.Probe.test_meas
#print axioms Matching.Probe.test_le
#print axioms Matching.height_flip
#print axioms Matching.height_le
#print axioms Matching.wall_flip
#print axioms Matching.flip_zero
#print axioms Matching.flip_last
#print axioms Matching.up_ne
#print axioms Matching.down_ne
#print axioms Matching.up_up
#print axioms Matching.down_down
#print axioms Matching.up_height
#print axioms Matching.down_height
#print axioms Matching.Probe.turn_sq
#print axioms Matching.Probe.turn_center
#print axioms Matching.Probe.turn_bound

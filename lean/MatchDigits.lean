import MatchRows
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

def pref (a : Branch) (n : ℕ) := (List.range n).map a

@[simp] theorem length_pref (a : Branch) (n : ℕ) : (pref a n).length = n := by
  simp [pref]

@[simp] theorem pref_zero (a : Branch) : pref a 0 = [] := rfl

theorem pref_succ (a : Branch) (n : ℕ) : pref a (n+1) = pref a n ++ [a n] := by
  simp [pref,List.range_succ]

theorem pref_append (a : Branch) (w : Stem) (j : ℕ) :
    w ++ [j] = pref a (w ++ [j]).length ↔ w = pref a w.length ∧ j = a w.length := by
  simp only [List.length_append,List.length_singleton,pref_succ]
  constructor
  · intro h
    have hr : [j] = [a w.length] := List.append_inj_right h (length_pref a _).symm
    exact ⟨List.append_inj_left h (length_pref a _).symm,by simpa using hr⟩
  · exact fun h => congrArg₂ (· ++ ·) h.1 (congrArg (fun t => [t]) h.2)

def BranchOf (T : Tree) (a : Branch) := ∀ n, pref a (n+1) ∈ T

def digit (m : Rows) (w : Stem) :=
  open Classical in if h : ∃ j, Stops m w j then h.choose else 0

def ray (m : Rows) : ℕ → Stem
  | 0 => []
  | n+1 => ray m n ++ [digit m (ray m n)]

def read (m : Rows) (n : ℕ) := digit m (ray m n)

theorem ray_pref (m : Rows) (n : ℕ) : ray m n = pref (read m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ray,pref_succ,← ih]; rfl

variable {T : Tree} {m : Rows} {w : Stem} {j k : ℕ}

theorem Rules.stops_digit (h : Rules T m) (hw : On m w 0) : Stops m w (digit m w) := by
  have he := h.terminates hw
  rw [digit,dif_pos he]
  exact he.choose_spec

theorem Rules.earlier (h : Rules T m) (hk : On m w k) (hj : j ≤ k) : On m w j := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; exact hk
  | succ k ih =>
    rcases hj.eq_or_lt with e|e
    · exact e.symm ▸ hk
    · exact ih (h.on_iff.mpr (.inl (h.advances.mp hk))) (Nat.le_of_lt_succ e)

theorem Rules.last_on (h : Rules T m) (hs : Stops m w j) (hk : On m w k) : k ≤ j := by
  by_contra! hf
  have hw := h.advances.mp (h.earlier hk hf)
  obtain ⟨x,hx,b,hy⟩ := (hs.and hw).exists
  rw [hx] at hy
  contradiction

theorem Rules.stop_iff (h : Rules T m) :
    Stops m w j ↔ On m w 0 ∧ j = digit m w := by
  constructor
  · intro hs
    have he := h.on_iff.mpr (.inr hs)
    have hz := h.earlier he (Nat.zero_le j)
    have hd := h.stops_digit hz
    exact ⟨hz,le_antisymm (h.last_on hd he) (h.last_on hs (h.on_iff.mpr (.inr hd)))⟩
  · rintro ⟨hw,rfl⟩
    exact h.stops_digit hw

theorem Rules.follows (h : Rules T m) (n : ℕ) : On m (ray m n) 0 := by
  induction n with
  | zero => exact h.root
  | succ n ih => exact h.extends_iff.mpr (h.stops_digit ih)

theorem Rules.branch (h : Rules T m) : BranchOf T (read m) := by
  intro n
  rw [← ray_pref,ray]
  obtain ⟨x,hx,hy⟩ := ((h.allowed _ _).and (h.stops_digit (h.follows n))).exists
  exact hx hy

theorem Rules.on_path (h : Rules T m) (w : Stem) :
    On m w 0 ↔ w = pref (read m) w.length := by
  induction w using List.reverseRecOn with
  | nil => exact iff_of_true h.root rfl
  | append_singleton w j ih =>
    rw [pref_append,h.extends_iff,h.stop_iff,ih]
    by_cases hw : w = pref (read m) w.length
    · have he : read m w.length = digit m w := by
        unfold read
        rw [ray_pref,← hw]
      rw [he]
    · simp [hw]

end Matching

#print axioms Matching.length_pref
#print axioms Matching.pref_zero
#print axioms Matching.pref_succ
#print axioms Matching.pref_append
#print axioms Matching.ray_pref
#print axioms Matching.Rules.stops_digit
#print axioms Matching.Rules.earlier
#print axioms Matching.Rules.last_on
#print axioms Matching.Rules.stop_iff
#print axioms Matching.Rules.follows
#print axioms Matching.Rules.branch
#print axioms Matching.Rules.on_path

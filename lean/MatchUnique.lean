import MatchCode
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

variable {T : Tree} {m : Rows} {w : Stem} {j k : ℕ}

theorem Rules.before (h : Rules T m) (hs : Stops m w k) (hj : j < k) :
    WaitRow m w j :=
  h.advances.mp (h.earlier (h.on_iff.mpr (.inr hs)) hj)

theorem Rules.parity_back (h : Rules T m) (n : ℕ) (hs : Stops m w (j+n)) :
    ∀ᵐ x ∂coins, flag (m w j x) = parityBit n x := by
  induction n generalizing j with
  | zero =>
    filter_upwards [hs] with x hx
    rw [Nat.add_zero] at hx
    rw [hx]
    rfl
  | succ n ih =>
    have hh := ih (j := j+1) (by rw [show j+1+n = j+(n+1) by omega]; exact hs)
    have hc := shift_mp.quasiMeasurePreserving.ae
      (p := fun y => flag (m w (j+1) y) = parityBit n y) hh
    filter_upwards [h.before hs (show j < j+(n+1) by omega),h.parity w j,hc] with x hx hy hz
    rw [parityBit,← hz,hy]
    exact demand_flag hx _

theorem Rules.stops_on_path (h : Rules T m)
    (hw : w = pref (read m) w.length) : Stops m w (read m w.length) := by
  have h' : read m w.length = digit m w := by
    unfold read
    rw [ray_pref,← hw]
  rw [h']
  exact h.stops_digit ((h.on_path w).mpr hw)

theorem Rules.reconstruct (h : Rules T m) (w : Stem) (j : ℕ) :
    m w j =ᵐ[coins] code (read m) w j := by
  by_cases hw : w = pref (read m) w.length
  · have hs := h.stops_on_path hw
    rcases lt_trichotomy j (read m w.length) with he|he|he
    · have hk := h.parity_back (j := j) (read m w.length - j) (w := w)
        (by rw [Nat.add_sub_of_le he.le]; exact hs)
      filter_upwards [hk,h.before hs he] with x hx hy
      rw [code,if_pos hw,if_pos he,← hx]
      exact wait_flag hy
    · subst j
      filter_upwards [hs] with x hx
      rw [code,if_pos hw,if_neg (lt_irrefl _),if_pos rfl]
      exact hx
    · have ho := h.off (w := w) (j := j) (fun ha => (not_le_of_gt he) (h.last_on hs ha))
      filter_upwards [ho] with x hx
      rw [code,if_pos hw,if_neg (not_lt_of_ge he.le),if_neg he.ne']
      exact hx
  · have ho := h.off (w := w) (j := j) fun ha =>
      hw ((h.on_path _).mp (h.earlier ha (Nat.zero_le _)))
    filter_upwards [ho] with x hx
    rw [code,if_neg hw]
    exact hx

theorem recover {a : Branch} {r : Rows} (h : Rules T r)
    (he : ∀ w j, r w j =ᵐ[coins] code a w j) : read r = a := by
  funext n
  have hs := h.stops_digit (h.follows n)
  obtain ⟨x,hx,hy⟩ := (hs.and (he _ _)).exists
  have hd := ((code_stops _ _ _ _).mp (hy.symm.trans hx)).2
  have hn : (ray r n).length = n := by rw [ray_pref,length_pref]
  rw [hn] at hd
  exact hd

theorem unique_branch (h : Rules T m) :
    ∃! a : Branch, BranchOf T a ∧ ∀ w j, m w j =ᵐ[coins] code a w j :=
  ⟨read m,⟨h.branch,h.reconstruct⟩,fun _ ha => (recover h ha.2).symm⟩

end Matching

#print axioms Matching.Rules.before
#print axioms Matching.Rules.parity_back
#print axioms Matching.Rules.stops_on_path
#print axioms Matching.Rules.reconstruct
#print axioms Matching.recover
#print axioms Matching.unique_branch

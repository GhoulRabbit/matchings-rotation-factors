import MatchPotential
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

variable {I : Type*} {c : I → Plan}

/-! On a reduced walk its tail has no repeated vertex by induction.
The reverse of the first edge could occur only as the very next move.
This lets one height increase strictly once and never decrease. -/

theorem climb (V : Space → ℝ) (x : Space) (a : Letter I) (w : List (Letter I))
    (hd : (points c x w).Nodup) (hh : w.head? ≠ some a)
    (h : ∀ z ∈ points c x w, ∀ b, move c b z ∈ points c x w →
      (z = x → b ≠ a) → V z ≤ V (move c b z)) :
    ∀ z ∈ points c x w, V x ≤ V z := by
  induction w generalizing x a with
  | nil => simp [points]
  | cons b w ih =>
    rw [points,List.nodup_cons] at hd
    rw [points] at h
    have hstep := h x (List.mem_cons_self ..) b
      (List.mem_cons_of_mem _ (start_mem _ _ _)) (fun _ e => hh (congrArg some e))
    have ht (z) (hz : z ∈ points c (move c b x) w) (d : Letter I)
        (he : move c d z ∈ points c (move c b x) w) : V z ≤ V (move c d z) :=
      h z (List.mem_cons_of_mem _ hz) d (List.mem_cons_of_mem _ he)
        (fun e => False.elim (hd.1 (e ▸ hz)))
    obtain ⟨d,hd'⟩ : ∃ d : Letter I, w.head? ≠ some d := by
      cases w with
      | nil => exact ⟨a,by simp⟩
      | cons l w =>
        refine ⟨revL l, ?_⟩
        rcases l with ⟨i,_|_⟩ <;> simp [revL]
    rw [points,List.forall_mem_cons]
    exact ⟨le_rfl,fun z hz => hstep.trans
      (ih _ d hd.2 hd' (fun t ht' y hy _ => ht t ht' y hy) z hz)⟩

theorem path_nodup (hc : Universal c) {x : Space} (hx : Regular c x)
    {w : List (Letter I)} (hw : Reduced w) : (points c x w).Nodup := by
  induction w generalizing x with
  | nil => simp [points]
  | cons a w ih =>
    rw [Reduced] at hw
    have ht := ih (hx.next a) hw.2
    obtain ⟨V,hstep,h⟩ := potential hc a (regular_points hx (a::w))
      (start_mem _ _ _) (List.mem_cons_of_mem _ (start_mem _ _ _))
    rw [points,List.nodup_cons]
    refine ⟨fun he => ?_,ht⟩
    have hle := climb V (move c a x) (revL a) w ht hw.1
      (fun z hz b hb => h z (List.mem_cons_of_mem _ hz) b (List.mem_cons_of_mem _ hb)) x he
    exact (not_le.mpr hstep) hle

theorem no_return (hc : Universal c) {x : Space} (hx : Regular c x)
    {w : List (Letter I)} (hw : Reduced w) (hne : w ≠ []) : walk c x w ≠ x := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a w =>
    have hn := path_nodup hc hx hw
    rw [points,List.nodup_cons] at hn
    intro he
    apply hn.1
    have hs := end_mem c (move c a x) w
    rw [walk] at he
    rwa [he] at hs

theorem separate_moves (hc : Universal c) {x : Space} (hx : Regular c x) :
    Function.Injective (fun a : Letter I => move c a x) := by
  intro a b he
  by_contra h
  have hne : revL b ≠ revL a := fun e => h (by simpa using congrArg revL e.symm)
  have hr : Reduced [a,revL b] := by simp [Reduced,hne]
  apply no_return hc hx hr (by simp)
  change move c (revL b) (move c a x) = x
  rw [show move c a x = move c b x from he,hx.good.2 b]

theorem free_ae [Countable I] (hc : Universal c) :
    ∀ᵐ x ∂law, ∀ w : List (Letter I), Reduced w → w ≠ [] → walk c x w ≠ x := by
  filter_upwards [regular_ae c] with x hx w hw hn using no_return hc hx hw hn

end Matching

#print axioms Matching.climb
#print axioms Matching.path_nodup
#print axioms Matching.no_return
#print axioms Matching.separate_moves
#print axioms Matching.free_ae

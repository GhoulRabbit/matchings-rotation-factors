import MatchReduction
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Coordinatewise convergence in measure, allowing the tree to vary. -/

def RowLimit {α : Type*} (l : Filter α) (r : α → Rows) (m : Rows) :=
  ∀ w j, Tendsto (fun i => coins {x | r i w j x ≠ m w j x}) l (𝓝 0)

variable {α : Type*} {l : Filter α} {a : Branch} {u : α → Branch}

theorem code_stable (ha : Tendsto u l (𝓝 a)) (w : Stem) (j : ℕ) :
    ∀ᶠ i in l, code (u i) w j = code a w j := by
  filter_upwards [ha.eventually (prefix_near a w.length),
    ha.eventually (agree_near a (w.length+1))] with i hi he
  have hd := he w.length (Nat.lt_succ_self _)
  funext x
  simp only [code,hi,hd]

theorem code_converges (ha : Tendsto u l (𝓝 a)) :
    RowLimit l (code ∘ u) (code a) := by
  intro w j
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [code_stable ha w j] with i hi
  simp [hi]

theorem ae_coin_eq {f g : Bits → Label} (h : f =ᵐ[coins] g) :
    coins {x | f x ≠ g x} = 0 := ae_iff.mp h

theorem meet_labels {f g : Bits → Label} (h : coins {x | f x ≠ g x} < 1) :
    ∃ x, f x = g x := by
  by_contra! he
  have hf : {x | f x ≠ g x} = Set.univ := Set.eq_univ_of_forall he
  simp [hf] at h

theorem branch_converges (h : RowLimit l (code ∘ u) (code a)) : Tendsto u l (𝓝 a) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_nhds_of_eventually_eq
  let w := pref a n
  have hn : w.length = n := length_pref a _
  have hv : ∀ᶠ i in l, coins {x | code (u i) w (a n) x ≠ code a w (a n) x} < 1 :=
    (h w (a n)).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hv] with i hi
  obtain ⟨x,hx⟩ := meet_labels hi
  have he : code a w (a n) x = .stop := (code_stops _ _ _ _).mpr (by rw [hn]; exact ⟨rfl,rfl⟩)
  have hd := ((code_stops _ _ _ _).mp (hx.trans he)).2.symm
  rw [hn] at hd
  exact hd

theorem convergence_iff {T : Tree} {S : α → Tree} {r : α → Rows} {m : Rows}
    (hr : ∀ i, Rules (S i) (r i)) (hm : Rules T m) :
    RowLimit l r m ↔ Tendsto (read ∘ r) l (𝓝 (read m)) := by
  have he : RowLimit l r m ↔ RowLimit l (code ∘ (read ∘ r)) (code (read m)) := by
    unfold RowLimit
    have eq (w j) : (fun i => coins {x | r i w j x ≠ m w j x}) =
        (fun i => coins {x | (code ∘ (read ∘ r)) i w j x ≠ code (read m) w j x}) := by
      funext i
      apply measure_congr
      filter_upwards [(hr i).reconstruct w j,hm.reconstruct w j] with x hx hy
      exact propext (show r i w j x ≠ m w j x ↔ code (read (r i)) w j x ≠ code (read m) w j x by rw [hx,hy])
    simp only [eq]
  exact he.trans ⟨branch_converges,code_converges⟩

end Matching

#print axioms Matching.code_stable
#print axioms Matching.code_converges
#print axioms Matching.ae_coin_eq
#print axioms Matching.meet_labels
#print axioms Matching.branch_converges
#print axioms Matching.convergence_iff

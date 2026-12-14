import MatchUnique
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

abbrev Switches := Stem → Bool

def enabled (s : Switches) : Tree := {w | s w}

def Rooted (s : Switches) : Prop := s [] ∧ ∀ w : Stem, s w → s w.dropLast

def solvable : Set Switches := {s | ∃ m, Rules (enabled s) m}

theorem agree_near (a : Branch) (n : ℕ) :
    ∀ᶠ z in 𝓝 a, ∀ i < n, z i = a i := by
  have e : ∀ᶠ z in 𝓝 a, ∀ i ∈ Finset.range n, z i = a i := by
    apply (Finset.eventually_all _).mpr
    intro i _
    exact ((continuous_apply i).tendsto a).eventually (p := fun t => t = a i)
      (by rw [nhds_discrete]; exact eventually_pure.mpr rfl)
  simpa only [Finset.mem_range] using e

theorem prefix_near (a : Branch) (n : ℕ) :
    ∀ᶠ z in 𝓝 a, pref z n = pref a n := by
  filter_upwards [agree_near a n] with z hz
  exact List.map_congr_left fun _ hi => hz _ (List.mem_range.mp hi)

theorem coordinate_continuous (n : ℕ) :
    Continuous (fun p : Switches × Branch => p.1 (pref p.2 n)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((continuous_apply (pref p.2 n)).comp continuous_fst).continuousAt.congr
  filter_upwards [(continuous_snd.tendsto p).eventually (prefix_near p.2 n)] with q hq
  simp [hq]

theorem analytic_rules : AnalyticSet solvable := by
  let E := {p : Switches × Branch | BranchOf (enabled p.1) p.2}
  have he : MeasurableSet E := by
    unfold E BranchOf
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun n =>
      (isClosed_eq (coordinate_continuous (n+1)) (continuous_const (y := true))).measurableSet
  have h : solvable = Prod.fst '' E := by
    ext s
    change (∃ m, Rules (enabled s) m) ↔ _
    rw [solve_iff]
    exact ⟨fun ⟨a,ha⟩ => ⟨(s,a),ha,rfl⟩,fun ⟨⟨_,a⟩,ha,rfl⟩ => ⟨a,ha⟩⟩
  rw [h]
  exact he.analyticSet_image measurable_fst

open Classical in
def panel (h : Branch → Branch) (x : Branch) (w : Stem) : Bool :=
  decide (∃ y : Branch, ∀ i < w.length, w[i]? = some (y i) ∧ h y i = x i)

theorem panel_iff (h x w) : panel h x w ↔
    ∃ y : Branch, ∀ i < w.length, w[i]? = some (y i) ∧ h y i = x i := by
  simp [panel]

theorem panel_rooted (h x) : Rooted (panel h x) := by
  refine ⟨(panel_iff _ _ _).mpr ⟨x,by simp⟩,?_⟩
  intro w hw
  obtain ⟨y,hy⟩ := (panel_iff _ _ _).mp hw
  apply (panel_iff _ _ _).mpr
  refine ⟨y,fun i hi => ?_⟩
  rw [List.length_dropLast] at hi
  rw [List.getElem?_dropLast,if_pos hi]
  exact hy i (by omega)

theorem panel_continuous (h) : Continuous (panel h) := by
  apply continuous_pi
  intro w
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [agree_near x w.length] with z hz
  apply Bool.eq_iff_iff.mpr
  rw [panel_iff,panel_iff]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,fun i hi => ⟨(hy i hi).1,(hy i hi).2.trans (hz i hi)⟩⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,fun i hi => ⟨(hy i hi).1,(hy i hi).2.trans (hz i hi).symm⟩⟩

theorem pref_lookup (a : Branch) (n i : ℕ) (hi : i < n) :
    (pref a n)[i]? = some (a i) := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp [pref]

theorem panel_path {h : Branch → Branch} (hc : Continuous h) (x a : Branch) :
    BranchOf (enabled (panel h x)) a ↔ h a = x := by
  constructor
  · intro hb
    have e (n) := (panel_iff h x (pref a (n+1))).mp (hb n)
    let y := fun n => (e n).choose
    have he (i n : ℕ) (hn : i ≤ n) : y n i = a i ∧ h (y n) i = x i := by
      have hi : i < n+1 := Nat.lt_succ_of_le hn
      obtain ⟨h₁,h₂⟩ := (e n).choose_spec i (by simpa using hi)
      rw [pref_lookup _ _ _ hi] at h₁
      exact ⟨Option.some.inj h₁.symm,h₂⟩
    have hy : Tendsto y atTop (𝓝 a) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop i] with n hn using (he i n hn).1
    have hx : Tendsto (h ∘ y) atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop i] with n hn using (he i n hn).2
    exact tendsto_nhds_unique ((hc.tendsto a).comp hy) hx
  · rintro rfl n
    apply (panel_iff _ _ _).mpr
    exact ⟨a,fun i hi => ⟨pref_lookup _ _ _ (by simpa using hi),rfl⟩⟩

theorem complete_analytic_rules :
    AnalyticSet solvable ∧ ∀ A : Set Branch, AnalyticSet A →
      ∃ s : Branch → Switches, Continuous s ∧ (∀ x, Rooted (s x)) ∧
        ∀ x, x ∈ A ↔ ∃ m, Rules (enabled (s x)) m := by
  refine ⟨analytic_rules,?_⟩
  intro A ha
  rw [AnalyticSet] at ha
  rcases ha with rfl|⟨h,hc,rfl⟩
  · let b : Switches := fun w => w.isEmpty
    refine ⟨fun _ => b, continuous_const,fun _ => ⟨rfl,?_⟩,?_⟩
    · intro w hw
      cases w <;> first | rfl | contradiction
    · intro x
      rw [solve_iff]
      refine ⟨fun hx => hx.elim,?_⟩
      rintro ⟨a,ha⟩
      have he : (pref a (0+1)).isEmpty = true := ha 0
      simp [pref_succ] at he
  · refine ⟨panel h,panel_continuous h,panel_rooted h,fun x => ?_⟩
    rw [solve_iff]
    exact exists_congr fun a => (panel_path hc x a).symm

end Matching

#print axioms Matching.agree_near
#print axioms Matching.prefix_near
#print axioms Matching.coordinate_continuous
#print axioms Matching.analytic_rules
#print axioms Matching.panel_iff
#print axioms Matching.panel_rooted
#print axioms Matching.panel_continuous
#print axioms Matching.pref_lookup
#print axioms Matching.panel_path
#print axioms Matching.complete_analytic_rules

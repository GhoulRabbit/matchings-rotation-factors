import MatchParity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Index a finite binary word by its completed natural-number
digits w and the number j of trailing zeroes. Its two children have
indices (w,j+1) and (w ++ [j],0). -/

abbrev Stem := List ℕ
abbrev Branch := ℕ → ℕ
abbrev Tree := Set Stem

inductive Label
  | off
  | stop
  | wait (b : Bool)
  deriving DecidableEq

instance : MeasurableSpace Label := ⊤
instance : DiscreteMeasurableSpace Label := ⟨fun _ => trivial⟩

def Active (l : Label) : Prop := l ≠ .off
def Waits (l : Label) : Prop := ∃ b, l = .wait b

def flag : Label → Bool
  | .wait b => b
  | _ => false

def demand : Label → Bool → Bool
  | .wait b, x => x ^^ b
  | _, _ => false

theorem active_iff (l) : Active l ↔ Waits l ∨ l = .stop := by
  cases l <;> simp [Active,Waits]

theorem wait_flag {l} (h : Waits l) : l = .wait (flag l) := by
  obtain ⟨b,rfl⟩ := h
  rfl

theorem demand_flag {l} (h : Waits l) (b) : flag l = (b ^^ demand l b) := by
  obtain ⟨d,rfl⟩ := h
  cases b <;> cases d <;> rfl

abbrev Rows := Stem → ℕ → Bits → Label

def IndependentEq (p q : Bits → Prop) : Prop :=
  ∀ᵐ z ∂coins.prod coins, p z.1 ↔ q z.2

theorem independent_constants {p q : Bits → Prop} (h : IndependentEq p q) :
    ((∀ᵐ x ∂coins, p x) ∧ (∀ᵐ y ∂coins, q y)) ∨
    ((∀ᵐ x ∂coins, ¬p x) ∧ (∀ᵐ y ∂coins, ¬q y)) := by
  have ha := Measure.ae_ae_of_ae_prod h
  obtain ⟨x,hx⟩ := ha.exists
  have hp : ∀ᵐ u ∂coins, p u ↔ p x := by
    filter_upwards [ha] with u hu
    obtain ⟨y,hy,h'⟩ := (hu.and hx).exists
    exact hy.trans h'.symm
  by_cases e : p x
  · exact .inl ⟨hp.mono (fun _ hu => hu.mpr e), hx.mono (fun _ hv => hv.mp e)⟩
  · exact .inr ⟨hp.mono (fun _ hu => mt hu.mp e), hx.mono (fun _ hv => mt hv.mpr e)⟩

theorem independent_iff {p q : Bits → Prop} (h : IndependentEq p q) :
    (∀ᵐ x ∂coins, p x) ↔ ∀ᵐ y ∂coins, q y := by
  rcases independent_constants h with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact iff_of_true hp hq
  · exact iff_of_false (fun e => (e.and hp).exists.elim fun _ hy => hy.2 hy.1)
      (fun e => (e.and hq).exists.elim fun _ hy => hy.2 hy.1)

structure Rules (T : Tree) (m : Rows) : Prop where
  measurable : ∀ w j, Measurable (m w j)
  root : ∀ᵐ x ∂coins, Active (m [] 0 x)
  allowed : ∀ w j, ∀ᵐ x ∂coins, m w j x = .stop → w ++ [j] ∈ T
  zero : ∀ w j, IndependentEq (fun x => Waits (m w j x))
    (fun y => Active (m w (j+1) y))
  one : ∀ w j, IndependentEq (fun x => m w j x = .stop)
    (fun y => Active (m (w ++ [j]) 0 y))
  parity : ∀ w j, ∀ᵐ x ∂coins, flag (m w (j+1) (shift x)) = demand (m w j x) (x 0)

def On (m : Rows) (w : Stem) (j : ℕ) := ∀ᵐ x ∂coins, Active (m w j x)
def WaitRow (m : Rows) (w : Stem) (j : ℕ) := ∀ᵐ x ∂coins, Waits (m w j x)
def Stops (m : Rows) (w : Stem) (j : ℕ) := ∀ᵐ x ∂coins, m w j x = .stop

variable {T : Tree} {m : Rows} {w : Stem} {j : ℕ}

theorem Rules.advances (h : Rules T m) :
    On m w (j+1) ↔ WaitRow m w j := (independent_iff (h.zero w j)).symm

theorem Rules.extends_iff (h : Rules T m) :
    On m (w ++ [j]) 0 ↔ Stops m w j := (independent_iff (h.one w j)).symm

theorem Rules.on_iff (h : Rules T m) :
    On m w j ↔ WaitRow m w j ∨ Stops m w j := by
  constructor
  · intro he
    rcases independent_constants (h.zero w j) with ⟨hw,_⟩|⟨hw,_⟩
    · exact .inl hw
    · right
      filter_upwards [he,hw] with x hx hy using ((active_iff _).mp hx).resolve_left hy
  · rintro (hw|hs)
    · filter_upwards [hw] with x hx using (active_iff _).mpr (.inl hx)
    · filter_upwards [hs] with x hx using (active_iff _).mpr (.inr hx)

theorem Rules.off (h : Rules T m) (hd : ¬On m w j) :
    ∀ᵐ x ∂coins, m w j x = .off := by
  have hn := mt h.on_iff.mpr hd
  rcases independent_constants (h.zero w j) with ⟨hw,_⟩|⟨hw,_⟩
  · exact (hn (.inl hw)).elim
  rcases independent_constants (h.one w j) with ⟨hs,_⟩|⟨hs,_⟩
  · exact (hn (.inr hs)).elim
  filter_upwards [hw,hs] with x hx hy
  by_contra hc
  exact ((active_iff _).mp hc).elim hx hy

theorem Rules.terminates (h : Rules T m) (hw : On m w 0) : ∃ j, Stops m w j := by
  by_contra he
  have hh (j : ℕ) : WaitRow m w j := by
    induction j with
    | zero => exact (h.on_iff.mp hw).resolve_right fun e => he ⟨0,e⟩
    | succ j ih => exact (h.on_iff.mp (h.advances.mpr ih)).resolve_right fun e => he ⟨_,e⟩
  let g (k : ℕ) := flag ∘ m w k
  apply no_infinite_wait (g := g) (Measurable.of_discrete.comp (h.measurable w 0))
  intro k
  filter_upwards [hh k,h.parity w k] with x hx hy
  unfold g
  simp only [Function.comp_apply,hy]
  exact demand_flag hx _

end Matching

#print axioms Matching.active_iff
#print axioms Matching.wait_flag
#print axioms Matching.demand_flag
#print axioms Matching.independent_constants
#print axioms Matching.independent_iff
#print axioms Matching.Rules.advances
#print axioms Matching.Rules.extends_iff
#print axioms Matching.Rules.on_iff
#print axioms Matching.Rules.off
#print axioms Matching.Rules.terminates

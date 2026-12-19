import Holant.ChannelFlagWalkPath

/-! A finite exponent gives a uniform signed walk budget on a partial labelling. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical ComplexOrder
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

open Channel.Filtration.Physical (Input)
variable {f : Input ℂ D I} {x y z : W.Point} {n : ℕ}
  {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

open Link

namespace Compressed
variable {J Y : Type} {X : J → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  (E : Links ℂ X) (Seed : J → Prop)
  (code : Y → J × Bool) (point : Y → W.Point)
  (U : ∀ a, Matrix (SpaceAt (point a)) (Doubled X (code a)) ℂ)

def routes (f : Input ℂ D I) :
    Edges ℂ (fun a => Doubled X (code a)) :=
  fun a b M => Route f (point a) (point b) (U a) (U b) M

abbrev named (f : Input ℂ D I) :=
  Walk.Lifted (X := Doubled X) code (routes code point U f)

def linked (f : Input ℂ D I) : Prop :=
  ∀ i j a b M,E i j a b M → ¬Tether E Seed i →
    named code point U f (i,a) (j,b) M ∧
    named code point U f (j,!b) (i,!a) M.dual.inv

variable {E Seed code point U}

theorem linked.step (h : linked E Seed code point U f) :
    ∀ i j M,doubled E Seed i j M → named code point U f i j M := by
  rintro ⟨i,a⟩ ⟨j,b⟩ M ⟨ht,he|he⟩
  · exact (h _ _ _ _ _ he ht).1
  have hr := (h _ _ _ _ _ he ht).2
  change named code point U f (j,!!b) (i,!!a) M.inv at hr
  rw [Bool.not_not,Bool.not_not] at hr
  exact hr.reverse (fun _ _ _ h => Route.rev h)

theorem named.scaled {i j : J × Bool} {M : Map ℂ (Doubled X i) (Doubled X j)}
    (h : named code point U f i j M) : M.Scaled := by
  rcases h with ⟨rfl,hm⟩|⟨a,b,P,rfl,rfl,hp,t⟩
  · rw [eq_of_heq hm]
    exact Map.scaled_refl
  rw [eq_of_heq hp]
  exact Route.unit t

abbrev bound (d : ℕ) {n : ℕ} (hn : 0 < n) := (Network.limit d n hn).choose

theorem linked.budget (h : linked E Seed code point U f)
    (hi : Function.Injective code) (hu : ∀ a,(U a)ᴴ * U a = 1)
    (hp : W.Period f n) (hn : 0 < n) {d : ℕ} (hd : ∀ i,Fintype.card (X i) ≤ d) :
    SignedBudget E Seed (bound d hn) := by
  refine ⟨(Network.limit d n hn).choose_spec.1,(Network.limit d n hn).choose_spec.2 _
    (paths_scaled (fun i j M he => named.scaled (h.step i j M he))) ?_ (fun i => hd i.1)⟩
  intro i M e
  have t := Walk.lifted (X := Doubled X) hi
    (R := routes code point U f) (fun _ _ _ h => Route.rev h)
    (fun _ _ _ _ _ h k => Route.comp h k) h.step e
  exact t.order hi (fun y _ h => Route.order hp h (hu y))

end Compressed

end Holant.Pauli.Sites.Selection

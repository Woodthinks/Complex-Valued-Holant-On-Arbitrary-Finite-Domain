import Framework.SignSearch

/-! A base sign pattern is chosen once per label. Each live edge orientation determines vertex bits relative to the bases, with a prescribed difference on every edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1040000
noncomputable section
namespace Holant.Framework.Incidence
open Realification Matrix Bond Structure

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → Tensor D (r i))
variable (X Y : Matrix D L ℂ)

abbrev Template {I : Type} (r : I → ℕ) := (i : I) → Fin (r i) → Bool

def Covers (p : Template r) := ∀ i (a : Fin (r i) → Bool),
  localize (f i) (letter X Y ∘ a) ≠ 0 → ∃ t : Bool, ∀ j, (a j ^^ p i j)=t

omit [Fintype L] in
theorem covers (h : Alternatives f X Y) : ∃ p, Covers f X Y p := by
  have u (i : I) : ∃ z : Fin (r i) → Bool, ∀ a : Fin (r i) → Bool,
      localize (f i) (letter X Y ∘ a) ≠ 0 → ∃ t : Bool, ∀ j, (a j ^^ z j)=t := by
    by_cases e : ∃ a : Fin (r i) → Bool, localize (f i) (letter X Y ∘ a) ≠ 0
    · obtain ⟨a,k⟩ := e
      exact ⟨a,fun b m => h i b a m k⟩
    exact ⟨fun _ => false,fun a m => (e ⟨a,m⟩).elim⟩
  choose p hp using u
  exact ⟨p,hp⟩

variable (p : Template r)

def stamp (q : E × Bool) :=
  p (G.label ((ports G).symm q).1) ((ports G).symm q).2

def discrepancy (e : E) := !(stamp G p (e,false) ^^ stamp G p (e,true))

def recover (x : V → Bool) (e : E) := x (owner G (e,false)) ^^ stamp G p (e,false)

omit [Fintype V] [Fintype E] [DecidableEq E] [Fintype L] in
theorem induces (b : Covers f X Y p) {s : E → Bool} (h : Live G f X Y s) :
    ∃ x : V → Bool, Solution G (discrepancy G p) x ∧ recover G p x=s := by
  have t (v : V) : ∃ bit : Bool, ∀ j, (face s (ports G ⟨v,j⟩) ^^ p (G.label v) j)=bit :=
    b _ (fun j => face s (ports G ⟨v,j⟩)) (h v)
  choose x hx using t
  have a (q : E × Bool) : x (owner G q)=(face s q ^^ stamp G p q) := by
    have e := hx ((ports G).symm q).1 ((ports G).symm q).2
    rw [Sigma.eta,Equiv.apply_symm_apply] at e
    exact e.symm
  refine ⟨x,fun e => ?_,?_⟩
  · rw [a,a,discrepancy]
    exact (show ∀ u i j : Bool, ((u ^^ false ^^ i) ^^ (u ^^ true ^^ j))=(!(i ^^ j))
      by decide) (s e) _ _
  funext e
  rw [recover,a]
  simp [face]

end Holant.Framework.Incidence

import Holant.Network
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Pair the odd vertices without changing any data wire or open port.
A packed vertex lists either one even or two odd input labels. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Parity
variable {I V U D E B R : Type} {r : I → ℕ} [CommSemiring R]

def Good (r : I → ℕ) (n : ℕ) (l : Fin n → I) :=
  (n = 1 ∧ ∀ i, Even (r (l i))) ∨ (n = 2 ∧ ∀ i, ¬Even (r (l i)))

structure Label (r : I → ℕ) where
  size : ℕ
  entries : Fin size → I
  valid : Good r size entries

def arity (a : Label r) := ∑ i, r (a.entries i)

theorem even_label (a : Label r) : Even (arity a) := by
  obtain ⟨n,l,h⟩ := a
  change Even (∑ i, r (l i))
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact Finset.even_sum _ (fun i _ => h i)
  · rw [Fin.sum_univ_two,Nat.even_add]
    simp [h]

def order (a : Label r) :
    (Σ j, Fin (r (a.entries j))) ≃ Fin (arity a) := finSigmaFinEquiv

def table (f : (i : I) → (Fin (r i) → D) → R)
    (a : Label r) (x : Fin (arity a) → D) :=
  ∏ j, f (a.entries j) (fun k => x (order a ⟨j,k⟩))

abbrev Parts (l : U → Label r) := Σ u, Fin (l u).size

def positions (l : U → Label r) :
    (Σ p : Parts l, Fin (r ((l p.1).entries p.2))) ≃ (Σ u, Fin (arity (l u))) :=
  (Equiv.sigmaAssoc (fun u j => Fin (r ((l u).entries j)))).trans
    (Equiv.sigmaCongrRight fun u => order (l u))

variable (H : Wiring (arity (r := r)) U E B)

def expand : Wiring r (Parts H.label) E B where
  label p := (H.label p.1).entries p.2
  pin := (positions H.label).trans H.pin

variable (f : (i : I) → (Fin (r i) → D) → R)

theorem expand_term [Fintype U] (x : E → D) (b : B → D) :
    (expand H).term f x b = H.term (table f) x b := by
  unfold Wiring.term
  rw [Fintype.prod_sigma]
  rfl

theorem expand_eval [Fintype D] [Fintype E] [DecidableEq E] [Fintype U] (b : B → D) :
    (expand H).eval f b = H.eval (table f) b :=
  Finset.sum_congr rfl fun x _ => expand_term H f x b

variable (G : Wiring r V E B)

structure Grouping (G : Wiring r V E B) (U : Type) where
  size : U → ℕ
  index : (Σ u, Fin (size u)) ≃ V
  valid : ∀ u, Good r (size u) (fun j => G.label (index ⟨u,j⟩))

namespace Grouping
variable {G} (g : Grouping G U)

def label (u : U) : Label r :=
  ⟨g.size u, fun j => G.label (g.index ⟨u,j⟩), g.valid u⟩

def pack : Wiring (arity (r := r)) U E B where
  label := g.label
  pin := (positions g.label).symm.trans
    ((Equiv.sigmaCongrLeft (β := fun v => Fin (r (G.label v))) g.index).trans G.pin)

theorem pack_term [Fintype U] [Fintype V] (x : E → D) (b : B → D) :
    g.pack.term (table f) x b = G.term f x b := by
  rw [← expand_term]
  apply Fintype.prod_equiv g.index
  rintro ⟨u,j⟩
  change f (G.label (g.index ⟨u,j⟩)) _ = f (G.label (g.index ⟨u,j⟩)) _
  apply congrArg
  funext a
  unfold Wiring.port
  change Sum.elim (fun p : E × Bool => x p.1) b
    (G.pin ((Equiv.sigmaCongrLeft (β := fun v => Fin (r (G.label v))) g.index)
      ((positions g.label).symm (positions g.label ⟨⟨u,j⟩,a⟩)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem pack_eval [Fintype D] [Fintype E] [DecidableEq E] [Fintype U] [Fintype V]
    (b : B → D) : g.pack.eval (table f) b = G.eval f b :=
  Finset.sum_congr rfl fun x _ => g.pack_term f x b

end Grouping
end Holant.Framework.Parity

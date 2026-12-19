import Holant.CartanDual
import Holant.ClassicalIncluded
import Holant.ClassicalGridDual

/-! The occupied frames identify reversed gates and opposite densities. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

omit [Fintype V] in
theorem core_match {p : Σ v, I v} (F : N.Core p) (G : N.Core (N.σ p)) (h : G = F.dual) :
    ∃ e : Fin F.n ≃ Fin G.n, (∀ x, (e x).val = x.val) ∧
      ∀ M : Op (Fin F.n), Channel.expand G.inc (mirror e M) = mirror (N.e p) (Channel.expand F.inc M) := by
  subst G
  refine ⟨Equiv.refl _,fun _ => rfl,fun M => ?_⟩
  exact Slot.Grid.reverse_expand _ _ M

def orientedEquiv (t : N.Sources) : N.Kept t.val ≃ N.Kept (N.σ t.val) :=
  (N.core_match _ _ (N.oriented_dual t)).choose

theorem oriented_number (t : N.Sources) (x : N.Kept t.val) :
    (N.orientedEquiv t x).val = x.val :=
  (N.core_match _ _ (N.oriented_dual t)).choose_spec.1 x

theorem oriented_expand (t : N.Sources) (M : Op (N.Kept t.val)) :
    Channel.expand (N.inclusion (N.σ t.val)) (mirror (N.orientedEquiv t) M) =
      mirror (N.e t.val) (Channel.expand (N.inclusion t.val) M) :=
  (N.core_match _ _ (N.oriented_dual t)).choose_spec.2 M

def returnSet (p : Σ v,I v) := returns (N.position p) S (N.inclusion p)

theorem oriented_gates (t : N.Sources) (M : Op (N.Kept t.val)) :
    mirror (N.orientedEquiv t) M ∈ N.returnSet (N.σ t.val) ↔ M ∈ N.returnSet t.val := by
  change (N.position (N.σ t.val)).Allows S (Channel.expand _ _) ↔
    (N.position t.val).Allows S (Channel.expand _ _)
  rw [N.oriented_expand]
  constructor
  · intro h
    have he := dual_order (N.dual t.val).inverse
    rw [double_dual] at he
    have hm := he.inverse.move (allows_dual h)
    exact (congrArg ((N.position t.val).Allows S) (mirror_back _ _)).mp hm
  exact fun h => (N.dual t.val).inverse.move (allows_dual h)

theorem active_balance (t : N.Sources) :
    ∃ c : ℂ, marginal I N.Kept N.activeKet (N.σ t.val) =
      c • mirror (N.orientedEquiv t) (marginal I N.Kept N.activeKet t.val) := by
  obtain ⟨c,_,hc⟩ := N.balanced t.val
  refine ⟨c,?_⟩
  have he : N.rho (N.σ t.val) = c • mirror (N.e t.val) (N.rho t.val) := by
    ext a b
    obtain ⟨x,rfl⟩ := (N.e t.val).surjective a
    obtain ⟨y,rfl⟩ := (N.e t.val).surjective b
    simp only [mirror,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.transpose_apply,
      Equiv.symm_apply_apply]
    exact congrArg (fun M => M y x) hc
  rw [N.lifted,N.lifted,← N.oriented_expand] at he
  have hh := congrArg (Channel.expand (N.inclusion (N.σ t.val))ᴴ) he
  have hi : (N.inclusion (N.σ t.val))ᴴ * N.inclusion (N.σ t.val) = 1 := (N.oriented _).iso
  rw [expand_pull hi] at hh
  have hu {X Y : Type} [Fintype Y] (U : Matrix X Y ℂ) (M : Op Y) :
      Channel.expand U (c • M) = c • Channel.expand U M := by
    rw [Channel.expand,Channel.expand,Matrix.mul_smul,Matrix.smul_mul]
  rwa [hu,expand_pull hi] at hh

end Holant.Pauli.Sites

import Holant.SixClosure
import Holant.SixMatched
import Holant.PlacementCone
import Holant.PlacementLayers

/-! Ordinary shapes, up to nonzero common scalars, supply the exact family
for the six-copy interpolation. The algebraic cone then inherits the
positive tests from the ordinary three-bundle identities. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Channel Pauli Matrix Interpolation
open scoped Kronecker

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {A : Bundle C}

/-- Membership witnessed by an actual ordinary shape up to nonzero scalar. -/
def ShapeReturn (S : Set (Gate A D)) {X : Type} (P : Placement C D X) (M : Op X) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧ Shape S P.bundle (P.encode (a • M))

omit [Nonempty D] [DecidableEq D] in
private theorem shape_adjoint_exact {S : Set (Gate A D)} {B : Bundle C} {M : Gate B D}
    (h : Shape S B M) (hg : ∀ T ∈ S, Tᴴ ∈ S) : Shape S B Mᴴ := by
  obtain ⟨W,hW,E,J,hJ,rfl⟩ := h
  let L : Block A B E W (Gate A D) := ⟨fun v => (J.label v)ᴴ,J.exit,J.entry⟩
  refine ⟨W,hW,E,L,fun w => hg _ (hJ w),?_⟩
  ext x y
  simp only [L,Block.value,Matrix.conjTranspose_apply,Matrix.of_apply,star_sum,star_prod,id_eq]

/-- Typed ordinary operations before taking any kind of closure. -/
def Rules.ofShapes {S : Set (Gate A D)} (identity : 1 ∈ S) (ports : ∀ c, Nonempty (A.port c))
    (adjoint : ∀ M ∈ S, Mᴴ ∈ S) : Rules C D where
  atPort P := {M | ShapeReturn S P M}
  one {X} _ {P} := by
    obtain ⟨a,ha,h⟩ := realized_one P.bundle identity ports
    refine ⟨a,ha,?_⟩
    rwa [Placement.encode_smul,Placement.encode_one]
  mul {X} _ {P} {M N} hM hN := by
    obtain ⟨a,ha,hM⟩ := hM
    obtain ⟨b,hb,hN⟩ := hN
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [show (a*b) • (M*N) = (a • M)*(b • N) by
      simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm a b],
      P.encode_mul]
    exact ((hM.together hN).relabel _ _).close
  adj {X} {P} {M} hM := by
    obtain ⟨a,ha,hM⟩ := hM
    refine ⟨star a,star_ne_zero.mpr ha,?_⟩
    rw [← Matrix.conjTranspose_smul, P.encode_adj]
    exact shape_adjoint_exact hM adjoint
  pair {X Y} {P Q} {M N} hM hN := by
    obtain ⟨a,ha,hM⟩ := hM
    obtain ⟨b,hb,hN⟩ := hN
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [show (a*b) • (M ⊗ₖ N) = (a • M) ⊗ₖ (b • N) by
      rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul],P.encode_pair]
    exact hM.together hN
  trace {X Y} _ {P Q} {M} hM := by
    obtain ⟨a,ha,hM⟩ := hM
    refine ⟨a,ha,?_⟩
    rw [← left_smul,P.encode_left Q]
    exact hM.close
  move {X Y} {P Q e} {M} h hM := by
    obtain ⟨a,ha,hM⟩ := hM
    obtain ⟨p,hp⟩ := h
    refine ⟨a,ha,?_⟩
    have he : P.encode (a • M.submatrix e e) =
        Bundle.relabel p p (Q.encode (a • M)) := by
      ext x y
      change a * M (e (P.view x y)) (e (P.view y x)) =
        a * M (Q.view (Bundle.pull p x) (Bundle.pull p y)) (Q.view (Bundle.pull p y) (Bundle.pull p x))
      rw [hp,hp]
    rw [he]
    exact hM.relabel p p
  reverse {X Y} {P Q} {M} hM := by
    obtain ⟨a,ha,hM⟩ := hM
    refine ⟨a,ha,?_⟩
    rw [show a • Register.reverseLast M = Register.reverseLast (a • M) from rfl, P.encode_reverse Q]
    exact hM
  turn {X} {P} {M} hM := by
    obtain ⟨a,ha,hM⟩ := hM
    refine ⟨a,ha,?_⟩
    rw [show a • shuffle M = shuffle (a • M) from rfl, P.encode_shuffle]
    exact hM.relabel _ _

variable {S : Set (Gate A D)} (identity : 1 ∈ S) (ports : ∀ c, Nonempty (A.port c))
  (adjoint : ∀ M ∈ S, Mᴴ ∈ S)

/-- The scalar-saturated cone of actual shapes is contained in the cone
of the synchronized span used for extending the tests. -/
theorem Rules.ofShapes_to_mixCone {X : Type} [Fintype X] (P : Placement C D X) {M : Op X}
    (hM : P.Allows S M) :
    pack M ∈ cone (pack '' (Rules.ofShapes identity ports adjoint).mix.atPort P) := by
  have hd := P.decode_cone hM
  rw [P.decode_encode] at hd
  apply cone_mono _ hd
  rintro _ ⟨_,⟨N,hN,rfl⟩,rfl⟩
  have hn : P.decode N ∈ (Rules.ofShapes identity ports adjoint).atPort P := by
    refine ⟨1,one_ne_zero,?_⟩
    rwa [one_smul,P.encode_decode]
  exact subset_cone _ ⟨P.decode N,has hn,rfl⟩

/-- If all scalar multiples of ordinary shapes pass each ordinary test,
every positive matrix in their algebraic cones has the matched form. -/
theorem physical_of_shape_tests (h : (Rules.ofShapes identity ports adjoint).tests) :
    Physical S := by
  let R := Rules.given identity ports fun M hM => (one_shape (adjoint M hM)).openCone
  have ht : R.tests := by
    intro X Y _ _ P Q M hM
    exact Rules.mix_closed h (Rules.ofShapes_to_mixCone identity ports adjoint (P.pair Q) hM)
  have hp : R.powers := fun hMps hM t => allows_powers hM (powerAt_hull hMps t)
  have hs : R.scales := by
    intro X P M hM a
    change P.Allows S (a • M)
    rw [Placement.Allows,Placement.encode_smul]
    exact OpenCone.smul hM _
  exact ⟨identity,ports,fun M hM => (one_shape (adjoint M hM)).openCone,
    fun P Q _ hM => Rules.positive ht hp hs (P := P) (Q := Q) hM⟩

end Holant.Six

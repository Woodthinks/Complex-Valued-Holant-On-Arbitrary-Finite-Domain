import Holant.ClassicalUniformPrefixMarginalLine
import Holant.ClassicalIndependence
import Holant.ClassicalRegister
import Holant.ClassicalUniformPrefixSurjective
import Holant.ClassicalUniformPrefixLineBlocks

/-! If the distinguished position is independent of the entire enlarged
prefix, every registered contraction has only its identity direction. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [DecidableEq Z] in
theorem contraction_of_reassociated_product (R : Op ((X × Y) × Z))
    (A : Op X) (D : Op (Y × Z)) (product : reassociate R = A ⊗ₖ D) (B : Op Z) :
    contraction R B = A ⊗ₖ contraction D B := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  simp only [contraction,Matrix.of_apply,Matrix.kronecker_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  have entry := congrFun (congrFun product (x,y,p)) (x',y',q)
  change R ((x,y),p) ((x',y'),q) = A x x' * D (y,p) (y',q) at entry
  rw [entry]
  ring

omit [Nonempty Y] [DecidableEq Z] in
/-- Products on the full enlarged marginal force the filtered
communication space into the identity direction on X. -/
theorem communicating_slices_identity (R : Op ((X × Y) × Z)) (H : Op X) (G : Op Y)
    (D : Op (Y × Z)) (P : Op ((X × X) × (Y × Y)))
    (hH : IsUnit H) (hG : IsUnit G) (communication : Communicates R H G P)
    (product : reassociate R = (H*H) ⊗ₖ D) :
    ∀ w ∈ LinearMap.range P.mulVecLin, ∀ y : Y × Y,
      ∃ c : ℂ, (fun x => w (x,y)) = c • flatten (1 : Op X) := by
  intro w hw y
  let A : Op (X × Y) := fun p q => w ((p.1,q.1),(p.2,q.2))
  have vectorA : vector A = w := by funext p; rfl
  have inRange : vector A ∈ LinearMap.range P.mulVecLin := vectorA.symm ▸ hw
  obtain ⟨B,equation⟩ := (communication A).mp inRange
  rw [contraction_of_reassociated_product R (H*H) D product B] at equation
  let Z₀ := G⁻¹ * contraction D B * G⁻¹
  have invRight : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have invLeft : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  have sandwich : G * Z₀ * G = contraction D B := by
    dsimp [Z₀]
    rw [← Matrix.mul_assoc G,← Matrix.mul_assoc G,invRight,Matrix.one_mul,Matrix.mul_assoc,invLeft,Matrix.mul_one]
  have target : (H ⊗ₖ G) * ((1 : Op X) ⊗ₖ Z₀) * (H ⊗ₖ G) =
      (H*H) ⊗ₖ contraction D B := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,sandwich]
  have unit := unit_filter H G hH hG
  have eqA : A = (1 : Op X) ⊗ₖ Z₀ := by
    apply unit.mul_right_inj.mp
    apply unit.mul_left_inj.mp
    exact equation.trans target.symm
  refine ⟨Z₀ y.1 y.2,?_⟩
  funext ⟨x,x'⟩
  change A (x,y.1) (x',y.2) = _
  rw [eqA]
  change (1 : Op X) x x' * Z₀ y.1 y.2 = Z₀ y.1 y.2 * (1 : Op X) x x'
  exact mul_comm _ _

theorem register_left_support_identity (R : Op ((X × Y) × Z)) (H : Op X) (G : Op Y)
    (D : Op (Y × Z)) (hH : IsUnit H) (hG : IsUnit G)
    (old : left R = (H*H) ⊗ₖ (G*G))
    (product : reassociate R = (H*H) ⊗ₖ D) :
    SupportOf (left (register R H G)) (Route.line (flatten (1 : Op X))) := by
  let P := register R H G
  have comm : Communicates R H G P := by
    simpa only [one_smul] using register_communicates R H G hH hG one_ne_zero
  have contain := contains_identity comm old
  have all := communicating_slices_identity R H G D P hH hG comm product
  apply left_support_line (powerAt_pos (positive_psd R H G) 0) (flatten (1 : Op X)) all
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨vector ((1 : Op X) ⊗ₖ (1 : Op Y)),contain,(y,y),?_⟩
  funext ⟨x,x'⟩
  change (1 : Op X) x x' * (1 : Op Y) y y = (1 : Op X) x x'
  simp

end Holant.Pauli.Change

namespace Holant.Pauli.Change.PrefixWindow
open Matrix Channel
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  [∀ i,DecidableEq (D i)] {f : Config D → ℂ} {ready : Ready f} {j : I}
  (W : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready W.s)

theorem middle_remains_product (nontrivial : 1 < ready.ranks.dim j)
    (later : ready.ranks.independent j (insert W.i W.s)) :
    ∃ D₀ : Op (Fin K.dim × D W.i),
      reassociate (W.middleDensity K) = reduced f (Bundle.one D j) ⊗ₖ D₀ := by
  let V := K.inclusion ⊗ₖ (1 : Op (D W.i))
  have isoV : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,K.isometry,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  have iso : ((1 : Op (D j)) ⊗ₖ V)ᴴ * ((1 : Op (D j)) ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,Matrix.one_mul,isoV,Matrix.one_kronecker_one]
  have full := W.remains_product nontrivial later
  rw [← W.middle_compressed K,PrefixSupport.jointInclusion,reassociate_expand_middle] at full
  have pulled := congrArg (expand (((1 : Op (D j)) ⊗ₖ V)ᴴ)) full
  rw [expand_pull iso,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    expand_pair] at pulled
  refine ⟨expand Vᴴ (reduced f W.larger),?_⟩
  simpa [Channel.expand] using pulled

theorem middle_remains_register_support (nontrivial : 1 < ready.ranks.dim j)
    (old : ready.ranks.independent j W.s)
    (later : ready.ranks.independent j (insert W.i W.s)) :
    SupportOf (left (register (W.middleDensity K) (root (reduced f (Bundle.one D j))) (root K.density)))
      (Route.line (flatten (1 : Op (D j)))) := by
  let _ : Nonempty (Fin K.dim) := ⟨⟨0,K.positiveDim⟩⟩
  obtain ⟨D₀,product⟩ := W.middle_remains_product K nontrivial later
  let H := root (reduced f (Bundle.one D j))
  let G := root K.density
  have hH : IsUnit H := (root_pd (ready.full j)).isUnit
  have hG : IsUnit G := (root_pd K.density_positive).isUnit
  have oldProduct : left (W.middleDensity K) = (H*H) ⊗ₖ (G*G) := by
    rw [show H*H = reduced f (Bundle.one D j) from root_sq (ready.full j).posSemidef,
      show G*G = K.density from root_sq K.density_positive.posSemidef]
    exact W.middle_left_independent K nontrivial old
  apply register_left_support_identity (W.middleDensity K) H G D₀ hH hG oldProduct
  simpa [H,root_sq (ready.full j).posSemidef] using product

theorem middle_remains_blocks (nontrivial : 1 < ready.ranks.dim j)
    (old : ready.ranks.independent j W.s)
    (later : ready.ranks.independent j (insert W.i W.s))
    (N : Blocks (D j × D j) (Fin K.dim × Fin K.dim)) {c : ℂ} (live : c ≠ 0)
    (rho : N.rho = c • register (W.middleDensity K)
      (root (reduced f (Bundle.one D j))) (root K.density)) :
    ∀ i,MatchedSpace.block N i = Route.line (flatten (1 : Op (D j))) := by
  apply MatchedSpace.blocks_eq_of_left_line N (flatten (1 : Op (D j)))
  rw [rho,left_smul]
  exact Center.scale_support (W.middle_remains_register_support K nontrivial old later) live

end Holant.Pauli.Change.PrefixWindow

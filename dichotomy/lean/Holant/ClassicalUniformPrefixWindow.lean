import Holant.ClassicalUniformPrefixSupport
import Holant.ClassicalUniformPrefixMarginal
import Holant.ClassicalUniformPrefixCompressed

/-! A fixed prefix window is compressed along the actual prefix support,
including when the original marginal has a nontrivial kernel. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel Bundle
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} (ready : Ready f) (j : I)

/-- The list order fixes these three sets independently of the branch. -/
structure PrefixWindow (h : Ready f) (k : I) where
  i : I
  s : Finset I
  ne : i ≠ k
  fresh : i ∉ s
  outside : k ∉ s

namespace PrefixWindow
variable {ready j} (W : Change.PrefixWindow ready j)

abbrev old := (view D W.s).add j W.outside

abbrev larger : Bundle D (insert W.i W.s) (Slice D W.s × D W.i) :=
  (view D W.s).pair (one D W.i) (by simp [W.fresh]) (by simp)

theorem valid : j ∉ insert W.i W.s := by simp [W.ne.symm,W.outside]

theorem disjoint : Disjoint (insert j W.s) {W.i} := by simp [W.ne,W.fresh]

theorem support : insert j (insert W.i W.s) = insert j W.s ∪ {W.i} := by
  ext i
  simp

def three : Bundle D (insert j (insert W.i W.s)) ((D j × Slice D W.s) × D W.i) :=
  W.old.pair (one D W.i) W.disjoint W.support

def density := reduced f W.three

theorem reassociate_density : reassociate W.density = reduced f (W.larger.add j W.valid) :=
  reduced_reassociate f (W.larger.add j W.valid) W.three (fun _ => rfl)

/-- If independence persists, every contraction at the new position
has the same scalar factor on the distinguished position. -/
theorem remains_product (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j (insert W.i W.s)) :
    reassociate W.density = reduced f (one D j) ⊗ₖ reduced f W.larger := by
  rw [W.reassociate_density]
  exact ready.product W.larger W.valid nontrivial independent

theorem remains_contraction (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j (insert W.i W.s))
    (B : Op (Slice D W.s × D W.i)) :
    contraction (reassociate W.density) B =
      (∑ y,∑ x,(reduced f W.larger) x y * B x y) • reduced f (one D j) := by
  rw [W.remains_product nontrivial independent,product_contraction]

/-- On the first change the same full contraction image holds for
arbitrary supported prefixes as for a minimal full-support window. -/
theorem change_surjective (nontrivial : 1 < ready.ranks.dim j)
    (dependent : ready.ranks.dependent j (insert W.i W.s)) :
    Function.Surjective (contraction (reassociate W.density)) := by
  rw [W.reassociate_density]
  exact ready.surjective W.larger W.valid nontrivial dependent

theorem prefix_marginal : right (left W.density) = reduced f (view D W.s) := by
  rw [density,three,reduced_left f W.old (one D W.i) W.disjoint W.support,old,rest]

/-- Move the prefix factor to the right, leaving the two active
positions together, before compression. -/
def prefixLast : Equiv (((D j × D W.i) × Slice D W.s)) (((D j × Slice D W.s) × D W.i)) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv := by rintro ⟨⟨x,z⟩,y⟩; rfl
  right_inv := by rintro ⟨⟨x,y⟩,z⟩; rfl

def prefixLastDensity : Op ((D j × D W.i) × Slice D W.s) :=
  W.density.submatrix W.prefixLast W.prefixLast

theorem prefixLastDensity_positive : W.prefixLastDensity.PosSemidef :=
  (reduced_psd f W.three).submatrix W.prefixLast

theorem prefixLast_marginal : right W.prefixLastDensity = reduced f (view D W.s) := by
  rw [← W.prefix_marginal]
  ext a b
  simp only [prefixLastDensity,prefixLast,density,Channel.right,Channel.left,
    Matrix.submatrix_apply,Matrix.of_apply,Fintype.sum_prod_type]
  rfl

variable [∀ i,DecidableEq (D i)] (K : Change.PrefixSupport ready W.s)

def compressedDensity : Op ((D j × D W.i) × Fin K.dim) :=
  expand (((1 : Op (D j × D W.i)) ⊗ₖ K.inclusion)ᴴ) W.prefixLastDensity

theorem compressedDensity_positive : (W.compressedDensity K).PosSemidef :=
  expand_pos _ W.prefixLastDensity_positive

/-- The original three-position marginal is exactly restored by the
intrinsic prefix inclusion, with all cross terms retained. -/
theorem prefixLast_compressed :
    expand ((1 : Op (D j × D W.i)) ⊗ₖ K.inclusion) (W.compressedDensity K) =
      W.prefixLastDensity := by
  apply Channel.right_support_compress K.inclusion W.prefixLastDensity_positive
  rw [W.prefixLast_marginal]
  exact K.support_fixes_marginal

/-- Put the compressed prefix back between the two active positions. -/
def compactMiddle : Equiv ((D j × Fin K.dim) × D W.i) ((D j × D W.i) × Fin K.dim) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv := by rintro ⟨⟨x,y⟩,z⟩; rfl
  right_inv := by rintro ⟨⟨x,z⟩,y⟩; rfl

def middleDensity : Op ((D j × Fin K.dim) × D W.i) :=
  (W.compressedDensity K).submatrix (W.compactMiddle K) (W.compactMiddle K)

theorem middleDensity_positive : (W.middleDensity K).PosSemidef :=
  (W.compressedDensity_positive K).submatrix (W.compactMiddle K)

private theorem expand_relabel {X Y X' Y' : Type}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (V : Matrix X Y ℂ) (R : Op Y) (e : X' ≃ X) (g : Y' ≃ Y) :
    (expand V R).submatrix e e = expand (V.submatrix e g) (R.submatrix g g) := by
  unfold expand
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

theorem middle_compressed :
    expand ((K.jointInclusion (j := j)) ⊗ₖ (1 : Op (D W.i))) (W.middleDensity K) =
      W.density := by
  have inclusion :
      (((1 : Op (D j × D W.i)) ⊗ₖ K.inclusion).submatrix
        W.prefixLast.symm (W.compactMiddle K)) =
        (K.jointInclusion (j := j)) ⊗ₖ (1 : Op (D W.i)) := by
    ext ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩
    change (1 : Op (D j × D W.i)) (x,z) (x',z') * K.inclusion y y' =
      ((1 : Op (D j)) x x' * K.inclusion y y') * (1 : Op (D W.i)) z z'
    by_cases hx : x = x' <;> by_cases hz : z = z' <;> simp [Matrix.one_apply,hx,hz]
  have h := congrArg (fun R => R.submatrix W.prefixLast.symm W.prefixLast.symm)
    (W.prefixLast_compressed K)
  rw [expand_relabel _ _ W.prefixLast.symm (W.compactMiddle K),inclusion] at h
  simpa [middleDensity,prefixLastDensity,Matrix.submatrix_submatrix] using h

/-- The old marginal of the compressed three-body state is precisely
the previously defined intrinsic joint marginal. -/
theorem middle_left : left (W.middleDensity K) = K.compressedJoint W.outside := by
  have old : expand (K.jointInclusion (j := j)) (left (W.middleDensity K)) =
      reduced f W.old := by
    rw [← left_expand (K.jointInclusion (j := j)) (B := (1 : Op (D W.i)))
      (by simp) (W.middleDensity K),W.middle_compressed K]
    exact reduced_left f W.old (one D W.i) W.disjoint W.support
  rw [PrefixSupport.compressedJoint,← old,expand_pull K.joint_isometry]

theorem middle_left_independent (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s) :
    left (W.middleDensity K) = K.jointDensity (j := j) := by
  rw [W.middle_left K,PrefixSupport.compressedJoint,← K.joint_expand W.outside nontrivial independent,
    expand_pull K.joint_isometry]

theorem middle_skip : skip (W.middleDensity K) = skip W.density := by
  have traced := congrArg Channel.left (W.prefixLast_compressed K)
  rw [left_expand (1 : Op (D j × D W.i)) K.isometry] at traced
  have expandOne (R : Op (D j × D W.i)) : expand (1 : Op (D j × D W.i)) R = R := by
    simp [Channel.expand]
  rw [expandOne] at traced
  have leftOriginal : left W.prefixLastDensity = skip W.density := by
    ext ⟨x,z⟩ ⟨x',z'⟩
    simp [prefixLastDensity,prefixLast,Channel.left,skip]
  have leftCompact : left (W.compressedDensity K) = skip (W.middleDensity K) := by
    ext ⟨x,z⟩ ⟨x',z'⟩
    simp [middleDensity,compactMiddle,Channel.left,skip]
  rw [leftOriginal,leftCompact] at traced
  exact traced

omit [∀ i,DecidableEq (D i)] in
theorem neighbour_product (nontrivial : 1 < ready.ranks.dim j)
    (pair : ready.ranks.independent j {W.i}) :
    skip W.density = reduced f (one D j) ⊗ₖ reduced f (one D W.i) := by
  have outside : j ∉ ({W.i} : Finset I) := by simp [W.ne.symm]
  refine Eq.trans ?_ (ready.product (one D W.i) outside nontrivial pair)
  refine reduced_skip f _ (view D W.s) W.three (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · simp [W.outside,W.fresh]
  · ext x
    simp

theorem middle_neighbour_product (nontrivial : 1 < ready.ranks.dim j)
    (pair : ready.ranks.independent j {W.i}) :
    skip (W.middleDensity K) = reduced f (one D j) ⊗ₖ reduced f (one D W.i) := by
  rw [W.middle_skip K,W.neighbour_product nontrivial pair]

omit [∀ i,DecidableEq (D i)] in
theorem prefix_density_trace : trace K.density = 1 := by
  rw [← expand_trace K.isometry K.density,K.expand_density]
  exact reduced_trace f (view D W.s) ready.normalized

/-- The original first-change splitting theorem applies to any fixed
prefix after its zero eigenspace has been removed. Its two product
marginals are supplied by the actual density. -/
theorem middle_extract (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (surjective : Function.Surjective (contraction (reassociate (W.middleDensity K))))
    (test : ∀ P : Op ((D j × D j) × (Fin K.dim × Fin K.dim)),
      pack P ∈ Interpolation.hull
        (positivePowers (positive (W.middleDensity K) (root (reduced f (one D j))) (root K.density))) →
      P.PosSemidef → P ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ Matched (c • P)) :
    ∃ (N : Blocks (D j × D j) (Fin K.dim × Fin K.dim)) (_ : Zero (Fin N.n))
      (Q : Splitting (D j) (Fin N.n)),
      ∀ i,Q.proj i = matrixProject (MatchedSpace.block N i) := by
  let _ : Nonempty (Fin K.dim) := ⟨⟨0,K.positiveDim⟩⟩
  exact obtain_split (W.middleDensity K) (ready.full j) K.density_positive (W.prefix_density_trace K)
    (W.middle_left_independent K nontrivial independent)
    (W.middle_neighbour_product K nontrivial pair) surjective test

/-- The splitting needs only the actual register's matched test, so
the physical history need not realize arbitrary members of the hull. -/
theorem middle_extract_matched (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j W.s)
    (pair : ready.ranks.independent j {W.i})
    (surjective : Function.Surjective (contraction (reassociate (W.middleDensity K))))
    {c : ℂ} (live : c ≠ 0)
    (matched : Matched (c • register (W.middleDensity K)
      (root (reduced f (one D j))) (root K.density))) :
    ∃ (N : Blocks (D j × D j) (Fin K.dim × Fin K.dim)) (_ : Zero (Fin N.n)),
      N.rho = c • register (W.middleDensity K) (root (reduced f (one D j))) (root K.density) ∧
      ∃ Q : Splitting (D j) (Fin N.n),
        ∀ i,Q.proj i = matrixProject (MatchedSpace.block N i) := by
  let _ : Nonempty (Fin K.dim) := ⟨⟨0,K.positiveDim⟩⟩
  let H := root (reduced f (one D j))
  let G := root K.density
  have hu : IsUnit H := (root_pd (ready.full j)).isUnit
  have hv : IsUnit G := (root_pd K.density_positive).isUnit
  have old : left (W.middleDensity K) = (H*H) ⊗ₖ (G*G) := by
    rw [show H*H = reduced f (one D j) from root_sq (ready.full j).posSemidef,
      show G*G = K.density from root_sq K.density_positive.posSemidef]
    exact W.middle_left_independent K nontrivial independent
  have neighbour : skip (W.middleDensity K) = (H*H) ⊗ₖ reduced f (one D W.i) := by
    rw [show H*H = reduced f (one D j) from root_sq (ready.full j).posSemidef]
    exact W.middle_neighbour_product K nontrivial pair
  have traceG : trace (G*G) = 1 := by
    rw [show G*G = K.density from root_sq K.density_positive.posSemidef]
    exact W.prefix_density_trace K
  exact splitting (register_communicates (W.middleDensity K) H G hu hv live)
    matched hu hv traceG old neighbour surjective

end PrefixWindow
end Holant.Pauli.Change

import Holant.ManyFourPortCone
import Holant.ManyPort
import Holant.SixSplit
import Holant.PlacementCone

/-! A failed positive test with a single physical wire on its first side
gives a reflected four-port witness in the original cone. The normalized
channel may live on a proper support, so the witness is embedded back into
the original wire before it is tested. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Six.Rules
open Channel Cook.Directed Matrix
open scoped Kronecker

variable {C D X Y Z K L : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype L] [DecidableEq L] [Fintype K]
    {R : Rules C D} {P : Placement C D X} {Q : Placement C D Y}
    {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ} {A : Matrix X Z ℂ} {B : Matrix Y L ℂ}

/-- The rearranged powers are available on the ambient wires before
the compressed matrix is read. -/
theorem ambient_power (hp : R.powers) (c : Compression V W A B)
    (hv : choi V ∈ R.atPort (P.pair Q)) (n : ℕ) (hn : 0 < n) :
    expand (A ⊗ₖ A) (shuffle (matrixAt pack (linear W ^ n))) ∈ R.atPort (P.pair P) := by
  have hr : ∀ m : ℕ, returnMatrix V ^ m ∈ R.atPort (P.pair P.dual) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact R.one
    | succ m ih => rw [pow_succ]; exact R.mul ih (R.transfer hp hv)
  have he := R.turn (hr n)
  rwa [c.positive_return hn, shuffle_expand] at he

end Holant.Six.Rules

namespace Holant.Many
open Cook.Directed Channel Matrix
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D : Type} [DecidableEq C]

/-- Name the two copies of a single physical wire by the two loops. -/
def spotPairSlots (D : Type) (i : C × Bool) :
    (Σ c, ((spot D i).pair (spot D i)).bundle.port c) ≃ Bool where
  toFun
    | ⟨_, .inl _⟩ => false
    | ⟨_, .inr _⟩ => true
  invFun
    | false => ⟨i.1, .inl ⟨(), rfl⟩⟩
    | true => ⟨i.1, .inr ⟨(), rfl⟩⟩
  left_inv := by rintro ⟨_, ⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩⟩ <;> cases h <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

private def wireTensor (M : Channel.Op (D × D)) : Four D :=
  fun x => M (x (false,false),x (true,false)) (x (false,true),x (true,true))

private theorem wireTensor_reflected {M : Channel.Op (D × D)} (h : M.IsHermitian) :
    Directed.Reflected (wireTensor M) := by
  intro a b c d
  exact congrArg (fun Q : Channel.Op (D × D) => Q (a,c) (b,d)) h.eq.symm

private theorem spot_tensor (i : C × Bool) (M : Channel.Op (D × D)) :
    orderedFour (spotPairSlots D i) (((spot D i).pair (spot D i)).encode M) =
      if i.2 then wireTensor Mᵀ else wireTensor M := by
  rcases i with ⟨c,b⟩
  cases b <;> rfl

private theorem pass_of_star {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {t : Marginal.Tensor X Y Z} (h : Marginal.Pass (star t)) : Marginal.Pass t := by
  intro a b c d
  have he := congrArg star (h a b c d)
  simpa [Marginal.lhs, Marginal.rhs, Marginal.first, Marginal.second, Marginal.joint,
    Pi.star_apply, star_sum, star_mul, mul_comm, mul_left_comm] using he

variable [Fintype C] [Fintype D] [DecidableEq D] [Nonempty D]

omit [DecidableEq D] [Nonempty D] in
private theorem wireTensor_split (M : Channel.Op (D × D)) :
    Six.flat M * (Six.flat M)ᴴ = splitJoint (wireTensor M) := by
  ext p q
  rw [Matrix.mul_apply]
  rfl

omit [Fintype C] [DecidableEq D] [Nonempty D] in
private theorem spot_reflected_and_fails (i : C × Bool) {M : Channel.Op (D × D)}
    (hh : M.IsHermitian) (hf : ¬ Marginal.Pass (Marginal.split (wireTensor M))) :
    let T := orderedFour (spotPairSlots D i) (((spot D i).pair (spot D i)).encode M)
    Directed.Reflected T ∧ ¬ Marginal.Pass (Marginal.split T) := by
  dsimp only
  rw [spot_tensor]
  split
  · have htranspose : (Mᵀ).IsHermitian := hh.transpose
    refine ⟨wireTensor_reflected htranspose,fun h => hf (pass_of_star ?_)⟩
    have he : wireTensor Mᵀ = star (wireTensor M) := by
      funext x
      exact congrArg (fun Q : Channel.Op (D × D) =>
        Q (x (false,true),x (true,true)) (x (false,false),x (true,false))) hh.eq.symm
    rw [he] at h
    exact h
  · exact ⟨wireTensor_reflected hh,hf⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y] {T : Op C D}

/-- Failure of a positive test with one physical position as its first
bundle gives a reflected failing split in the physical four-port cone. -/
theorem spot_positive_failure (hb : Balanced T) (i : C × Bool) (Q : Placement C D Y)
    {M : Channel.Op (D × Y)} (hM : ((spot D i).pair Q).Allows (start T) M)
    (hf : ¬ Pauli.Reader.Pass M) : ∃ N : Channel.Op (D × D),
    ((spot D i).pair (spot D i)).Allows (start T) N ∧
    (let U := orderedFour (spotPairSlots D i) (((spot D i).pair (spot D i)).encode N)
     Directed.Reflected U ∧ ¬ Marginal.Pass (Marginal.split U)) := by
  unfold Pauli.Reader.Pass at hf
  push Not at hf
  obtain ⟨hps,hn,hfail⟩ := hf
  have ht : 0 < trace M :=
    lt_of_le_of_ne hps.trace_nonneg (Ne.symm (mt hps.trace_eq_zero_iff.mp hn))
  let M' := (trace M)⁻¹ • M
  have hM' : ((spot D i).pair Q).Allows (start T) M' := by
    change ((spot D i).pair Q).Allows (start T) ((trace M)⁻¹ • M)
    rw [Placement.Allows, Placement.encode_smul]
    exact OpenCone.smul hM _
  have hM'ps : M'.PosSemidef := hps.smul (inv_nonneg.mpr ht.le)
  have hM't : trace M' = 1 := by
    change trace ((trace M)⁻¹ • M) = 1
    rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  have hM'f : ¬ Matched M' := hfail _ (inv_ne_zero ht.ne')
  obtain ⟨V,hV⟩ := exists_choi hM'ps
  rw [← hV] at hM' hM't hM'f
  obtain ⟨m,n,A,B,W,c,hc⟩ := normalized_criterion V hM't
  have hWf : ¬ IsProjection W := mt hc.mpr hM'f
  have hWt : trace (choi W) = 1 := c.trace.trans hM't
  have : Nonempty (Fin m) := by
    by_contra! hn₀
    simp [Matrix.trace] at hWt
  obtain ⟨k,hk,_,_,hbad⟩ := failing_power c.active hWf 0
  let R := Six.Rules.given (start_one T) (fun _ => ⟨()⟩) (balanced_start hb)
  have hpow : R.powers := fun h hN t => allows_powers hN (powerAt_hull h t)
  let N := Channel.expand (A ⊗ₖ A) (shuffle (matrixAt Channel.pack (linear W ^ k)))
  have hN : ((spot D i).pair (spot D i)).Allows (start T) N :=
    Six.Rules.ambient_power hpow c hM' k hk
  have hNf : ¬ Marginal.Pass (Marginal.split (wireTensor N)) := by
    intro h
    have hflat := (passes_choi_iff _).mpr h
    change Channel.Passes (splitJoint (wireTensor N)) at hflat
    rw [← wireTensor_split] at hflat
    have hf := Six.flat_restrict c.first c.first hflat
    rw [Six.split_bend] at hf
    exact hbad ((passes_choi_iff _).mp hf)
  have hNh : N.IsHermitian := by
    have he : shuffle (matrixAt Channel.pack (linear W ^ k)) = rearrange (linear W ^ k) := by
      rw [← diagramMatrix_bend]
      rfl
    change Nᴴ = N
    unfold N
    rw [he, expand_star, (rearrange_hermitian (linear_power_star W k)).eq]
  exact ⟨N,hN,spot_reflected_and_fails i hNh hNf⟩

section Alphabet

variable {F : Alphabet D} {G : Instance F} {U : Op (Color G) D}

/-- Once passing bouquets are algebraically closed, the original test
implies every one-physical-wire positive test on the packed representative. -/
theorem spot_positive_of_directed
    (closed : Interpolation.hull {V : Four D | Directed.PassesBase V} = {V | Directed.PassesBase V})
    (hF : Directed.Passes F) (hU : U ∈ closure (orbit (network G))) (hb : Balanced U)
    (i : Color G × Bool) (Q : Placement (Color G) D Y) {M : Channel.Op (D × Y)}
    (hM : ((spot D i).pair Q).Allows (start U) M) : Pauli.Reader.Pass M := by
  by_contra h
  obtain ⟨N,hN,hr,hf⟩ := spot_positive_failure hb i Q hM h
  exact fails_of_reflected_openCone closed hU hN (spotPairSlots D i) hr hf hF

end Alphabet

end Holant.Many

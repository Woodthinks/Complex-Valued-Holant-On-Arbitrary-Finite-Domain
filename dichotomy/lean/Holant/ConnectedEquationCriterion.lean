import Holant.ConnectedEquationFold
import Holant.ConnectedShapeBlock
import Holant.MatchedCovers
import Holant.BinaryAlphabet

/-! A positive test on a minimum of a packed network is equivalent to
ordinary four-port tests on the original network. Only blocks with two
copies of one colour on the boundary are needed. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Interpolation Matrix Pauli
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

/-- The normalized positive criterion at every nonzero minimum, without
any assumption of algebraicity on the packed entries. -/
def PackedMatched (T : Op (Fin n) D) : Prop :=
  ∀ U ∈ closure (orbit T), (∀ V ∈ closure (orbit T), normSq U ≤ normSq V) → U ≠ 0 →
    ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (P : Placement (Fin n) D X) (Q : Placement (Fin n) D Y)
      {M : Channel.Op (X × Y)}, (P.pair Q).Allows (start U) M →
      M.PosSemidef → M ≠ 0 → Channel.Matched ((trace M)⁻¹ • M)

/-- The ordinary tests have no adjoint vertices or limits. -/
def DoubledTests (T : Op (Fin n) D) : Prop :=
  ∀ (i : Fin n × Bool) {W : Type} [Fintype W] {E : Bundle (Fin n)}
    (J : Block (root (Fin n)) (FoldLoops.pair D i).bundle E W Bool),
      Directed.PassesBase (orderedFour (spotPairSlots D i) (J.value (padded T)))

private def blank (D : Type) : Alphabet D where
  count := 1
  arity _ := 2
  entry _ _ := 0
  algebraic _ _ := isAlgebraic_zero

private def blankGraph (D : Type) (n : ℕ) : Instance (blank D) where
  vertices := n
  edges := n
  graph := {
    label _ := some (0 : Fin 1)
    pin := (Equiv.sigmaEquivProd _ _).trans
      (((Equiv.refl _).prodCongr Diagram.loopNo.symm).trans (Equiv.sumEmpty _ _).symm) }

private theorem blank_network (i : Fin n) : network (blankGraph D n) = 0 := by
  ext x y
  rw [network_entry]
  exact Finset.prod_eq_zero (Finset.mem_univ i) rfl

variable [Nonempty D] {T U : Op (Fin n) D}

private theorem doubled_zero : DoubledTests (0 : Op (Fin n) D) := by
  intro i W hW E J
  have hp : Directed.Passes (blank D) := BinaryFactors.passes_binary (fun _ => le_rfl)
  have hu : (0 : Op (Fin n) D) ∈ closure (orbit (network (blankGraph D n))) := by
    rw [blank_network i.1]
    exact subset_closure (mem_orbit _)
  exact shape_orderedFour_passes hp hu (CutShape.shape_of_block 0 J) (spotPairSlots D i)

theorem doubled_of_minimum (hu : U ∈ closure (orbit T)) (h : U ≠ 0 → Physical (start U)) :
    DoubledTests T := by
  intro i W hW E J
  apply (block_four_passes_orbit hu J (spotPairSlots D i)).mp
  by_cases hz : U = 0
  · rw [hz]
    exact doubled_zero i J
  exact FoldLoops.passes i (h hz) (CutShape.shape_of_block U J).openCone

theorem DoubledTests.cone (h : DoubledTests T) (hu : U ∈ closure (orbit T))
    (i : Fin n × Bool) {M : Gate (FoldLoops.pair D i).bundle D}
    (hm : OpenCone (start U) (FoldLoops.pair D i).bundle M) :
    Directed.PassesBase (orderedFour (spotPairSlots D i) M) := by
  let B := (FoldLoops.pair D i).bundle
  let f := fun v : State B D × State B D → ℂ => orderedFour (spotPairSlots D i) (mat v)
  have hf : f (tab M) ∈ hull {V : Four D | Directed.PassesBase V} := by
    apply hull_substitution (f := f) (fun _ => Regular.var _) _ hm
    rintro _ ⟨a,_,⟨N,hN,rfl⟩,rfl⟩
    obtain ⟨W,hW,E,J,rfl⟩ := CutShape.block_of_shape U hN
    exact subset_hull _ (((block_four_passes_orbit hu J (spotPairSlots D i)).mpr (h i J)).smul a)
  rw [Directed.passes_hull] at hf
  exact hf

theorem DoubledTests.physical (h : DoubledTests T) (hu : U ∈ closure (orbit T))
    (hb : Balanced U) : Physical (start U) := by
  refine ⟨start_one U,fun _ => ⟨()⟩,balanced_start hb,?_⟩
  intro X Y _ _ P Q M hM
  classical
  refine positive_of_spot (start_one U) (fun _ => ⟨()⟩) (balanced_start hb) ?_ P Q hM
  intro i Z _ R N hN
  by_contra bad
  obtain ⟨L,hL,hr,hf⟩ := spot_positive_failure hb i R hN bad
  have hn : orderedFour (spotPairSlots D i) ((FoldLoops.pair D i).encode L) ≠ 0 := by
    intro hz
    apply hf
    intro x y z w
    simp [hz,Marginal.split,Marginal.lhs,Marginal.rhs,Marginal.joint]
  exact Directed.base_failure (Directed.reflected_balanced hr) hn hf (h.cone hu i hL)

theorem packedMatched_iff_doubled (T : Op (Fin n) D) : PackedMatched T ↔ DoubledTests T := by
  constructor
  · intro h
    obtain ⟨U,hu,m⟩ := minimum T
    apply doubled_of_minimum hu
    intro hn
    refine ⟨start_one U,fun _ => ⟨()⟩,balanced_start (balance hu m),?_⟩
    intro X Y _ _ P Q M hM
    exact (pass_iff_trace M).mpr (h U hu m hn P Q hM)
  intro h U hu m _ X Y _ _ P Q M hM
  exact (pass_iff_trace M).mp ((h.physical hu (balance hu m)).positive P Q hM)

theorem packedMatched_iff_representative {F : Alphabet D} (G : Instance F) :
    PackedMatched (network G) ↔ ∀ R : Representative G, R.val ≠ 0 → R.Matched := by
  constructor
  · exact fun h R => h R.val R.limit R.minimal
  intro h
  obtain ⟨R⟩ := representative_exists G
  exact (packedMatched_iff_doubled _).mpr
    (doubled_of_minimum R.limit fun hn => R.matched_iff.mp (h R hn))

end Holant.Many

import Holant.BouquetOrdinary
import Holant.ManyBundlePower

/-! The physical fixed-base condition has a closed Euclidean realization on
balanced bouquets. It contains the passing locus and excludes a reflected
bouquet whose distinguished four-port split fails. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Cook.Directed Channel Pauli Matrix Filter Topology Gauge
open scoped MatrixOrder ComplexOrder Kronecker

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- Test one exact, adjoint-augmented block at every choice of signed
placement. Since its combinatorial data are fixed, its entries vary
polynomially in the original bouquet and its conjugate. -/
def BlockTests (T : Four D) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] (P : Placement Bool D X) (Q : Placement Bool D Y)
    {W : Type} [Fintype W] {E : Bundle Bool}
    (K : Block base (P.pair Q).bundle E W Label),
    let M := (P.pair Q).decode (K.value (gate T))
    Channel.Passes (M * Mᴴ)

omit [Nonempty D] in
private theorem gate_in_start {T : Four D} (hb : Directed.Balanced T) (l : Label) :
    OpenCone (Cook.Directed.start T) base (gate T l) := by
  cases l with
  | identity => exact (one_shape (Cook.Directed.start_one T)).openCone
  | tensor b =>
    cases b
    · exact (one_shape (Cook.Directed.start_gate T)).openCone
    · exact Cook.Directed.balanced_gate hb

theorem blockTests_of_physical {T : Four D} (hb : Directed.Balanced T)
    (H : Physical (Cook.Directed.start T)) : BlockTests T := by
  intro X Y _ _ P Q W _ E K
  have h : (P.pair Q).Allows (Cook.Directed.start T) ((P.pair Q).decode (K.value (gate T))) := by
    rw [Placement.Allows,Placement.encode_decode]
    exact OpenCone.block K _ fun _ => gate_in_start hb _
  exact Six.Rules.tests_given H h

omit [Fintype D] [Nonempty D] in
private theorem starters_adjoint_closed {T : Four D} (M : Gate base D) :
    M ∈ starters T → Mᴴ ∈ starters T := by
  rintro ⟨l,rfl⟩
  cases l with
  | identity => exact ⟨.identity, Matrix.conjTranspose_one.symm⟩
  | tensor b =>
    cases b
    · exact ⟨.tensor true,rfl⟩
    · exact ⟨.tensor false,(Matrix.conjTranspose_conjTranspose _).symm⟩

theorem physical_of_blockTests {T : Four D} (hb : Directed.Balanced T) (H : BlockTests T) :
    Physical (Cook.Directed.start T) := by
  let R := Six.Rules.ofShapes (S := starters T) (⟨.identity,rfl⟩ : 1 ∈ starters T)
    (fun _ => ⟨()⟩) starters_adjoint_closed
  have ht : R.tests := by
    intro X Y _ _ P Q M hM
    obtain ⟨a,ha,W,hW,E,J,hJ,he⟩ := hM
    choose tags htags using hJ
    let K : Block base (P.pair Q).bundle E W Label := ⟨tags,J.entry,J.exit⟩
    have hK : K.value (gate T) = (P.pair Q).encode (a • M) := by
      rw [← he]
      ext x y
      simp only [Block.value,Matrix.of_apply,K,htags,id_eq]
    have h := H P Q K
    dsimp only at h
    rw [hK,(P.pair Q).decode_encode,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at h
    exact Six.Rules.passes_of_scale (mul_ne_zero ha (star_ne_zero.mpr ha)) h
  have hP : Physical (starters T) := Six.physical_of_shape_tests _ _ _ ht
  refine ⟨Cook.Directed.start_one T,fun _ => ⟨()⟩,Cook.Directed.balanced_start hb,?_⟩
  intro X Y _ _ P Q M hM
  apply hP.positive P Q
  apply OpenCone.substitute _ hM
  rintro _ ⟨b,rfl⟩
  cases b
  · exact (one_shape (⟨.identity,rfl⟩ : (1 : Gate base D) ∈ starters T)).openCone
  · exact (one_shape (⟨.tensor false,rfl⟩ : Cook.Directed.physical T ∈ starters T)).openCone

private theorem passes_matrix_closed {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] : IsClosed {M : Op (X × Y) | Channel.Passes M} := by
  have hL : Continuous (left (X := X) (Y := Y)) := by
    apply continuous_matrix
    intro i j
    exact continuous_finsetSum _ fun a _ => continuous_id.matrix_elem (i,a) (j,a)
  have hA : Continuous (fun M : Op (X × Y) => left M ⊗ₖ (1 : Op Y)) := by
    apply continuous_matrix
    rintro ⟨i,a⟩ ⟨j,b⟩
    exact (hL.matrix_elem i j).mul continuous_const
  have hB : Continuous (fun M : Op (X × Y) => (1 : Op X) ⊗ₖ right M) := by
    apply continuous_matrix
    rintro ⟨i,a⟩ ⟨j,b⟩
    exact continuous_const.mul (continuous_right.matrix_elem a b)
  have hEq : {M : Op (X × Y) | Channel.Passes M} =
      {M : Op (X × Y) | (left M ⊗ₖ (1 : Op Y)) * M * ((1 : Op X) ⊗ₖ right M) =
        ((1 : Op X) ⊗ₖ right M) * M * (left M ⊗ₖ (1 : Op Y))} := by
    ext M
    exact Channel.passes_iff M
  rw [hEq]
  exact isClosed_eq ((hA.matrix_mul continuous_id).matrix_mul hB)
    ((hB.matrix_mul continuous_id).matrix_mul hA)

omit [Nonempty D] in
theorem blockTests_closed : IsClosed {T : Four D | BlockTests T} := by
  classical
  refine IsSeqClosed.isClosed fun u T hu ht => ?_
  intro X Y _ _ P Q W _ E K
  have hgate (l : Label) (x y : State base D) : Continuous (fun T : Four D => gate T l x y) := by
    cases l with
    | identity => exact continuous_const
    | tensor b =>
      cases b
      · exact continuous_apply _
      · exact (continuous_apply _).star
  have hd : Continuous (fun T : Four D => (P.pair Q).decode (K.value (gate T))) := by
    apply continuous_matrix
    intro x y
    exact continuous_finsetSum _ fun z _ => continuous_finsetProd _ fun k _ => hgate _ _ _
  exact passes_matrix_closed.mem_of_tendsto ((hd.matrix_mul hd.matrix_conjTranspose).tendsto T |>.comp ht)
    (.of_forall fun n => hu n P Q K)

/-- The fixed-base physical condition expressed through a balanced tuple
with the same values on every cover. -/
def PhysicalBase (T : Four D) : Prop :=
  ∃ U : Four D, Directed.Balanced U ∧ (∀ c : Cover, c.value U = c.value T) ∧
    (U = 0 ∨ Physical (Cook.Directed.start U))

theorem physicalBase_of_passesBase {T : Four D} (h : Directed.PassesBase T) : PhysicalBase T := by
  let U := Gauge.minimizer T
  have hb : Directed.Balanced U := Gauge.minimizer_balanced T
  refine ⟨U,hb,Gauge.closure_invariant (Gauge.minimizer_mem T),?_⟩
  by_cases hz : U = 0
  · exact Or.inl hz
  · exact Or.inr (physical_of_ordinary hb (h U (Gauge.minimizer_mem T) hb hz))

theorem physicalBase_closed : IsClosed {T : Four D | PhysicalBase T} := by
  refine IsSeqClosed.isClosed fun s T hs ht => ?_
  choose U hb hv hP using hs
  have hbound (n : ℕ) : energy (U n) ≤ energy (s n) := by
    obtain ⟨r,hr⟩ := (Invariant.covers_iff_minimizers (U n) (s n)).mp (hv n)
    obtain ⟨q,hq⟩ := Gauge.balanced_unique (Gauge.minimizer_mem (U n)) (Gauge.mem_closure (U n))
      (Gauge.minimizer_balanced (U n)) (hb n)
    calc
      energy (U n) = energy (Gauge.minimizer (U n)) :=
        (congrArg energy hq.symm).trans (Gauge.rotate_energy _ _)
      _ = energy (Gauge.minimizer (s n)) := by rw [← hr, Gauge.rotate_energy]
      _ ≤ energy (s n) := Gauge.minimizer_le _ _ (Gauge.mem_closure _)
  obtain ⟨b,hbnd⟩ := ((energy_continuous.tendsto T).comp ht).bddAbove_range
  obtain ⟨V,_,φ,hφ,hV⟩ := (energy_sublevel_compact b).tendsto_subseq fun n =>
    (hbound n).trans (hbnd (Set.mem_range_self n))
  have hbal : Directed.Balanced V := (Gauge.balanced_closed D).mem_of_tendsto hV
    (.of_forall fun n => hb (φ n))
  have hval (c : Cover) : c.value V = c.value T := by
    apply tendsto_nhds_unique ((Gauge.value_continuous c |>.tendsto V).comp hV)
    exact ((Gauge.value_continuous c |>.tendsto T).comp (ht.comp hφ.tendsto_atTop)).congr
      (fun n => (hv (φ n) c).symm)
  have he : IsClosed {T : Four D | T = 0 ∨ BlockTests T} :=
    (isClosed_eq continuous_id continuous_const).union blockTests_closed
  have hp : ∀ᶠ n in atTop, U (φ n) = 0 ∨ BlockTests (U (φ n)) := .of_forall fun n =>
    (hP (φ n)).imp_right (blockTests_of_physical (hb (φ n)))
  exact ⟨V,hbal,hval,(he.mem_of_tendsto hV hp).imp_right (physical_of_blockTests hbal)⟩

/-- The distinguished split of the bouquet itself is one of the positive
tests of its physical cone. -/
theorem split_of_physical {T : Four D} (H : Physical (Cook.Directed.start T)) :
    Marginal.Pass (Marginal.split T) := by
  let P := Many.spot D (false,false)
  let Q := Many.spot D (true,false)
  let M : Op (D × D) := Matrix.of fun a b => T (Cover.args a.1 b.1 a.2 b.2)
  let e : Bundle.Match base (P.pair Q).bundle := fun c =>
    match c with
    | false =>
      ⟨fun _ => .inl ⟨(),rfl⟩,fun _ => (),fun _ => rfl,by
        rintro (⟨⟨⟩,h⟩|⟨_,h⟩)
        · rfl
        · cases h⟩
    | true =>
      ⟨fun _ => .inr ⟨(),rfl⟩,fun _ => (),fun _ => rfl,by
        rintro (⟨_,h⟩|⟨⟨⟩,h⟩)
        · cases h
        · rfl⟩
  have he : (P.pair Q).encode M = Bundle.relabel e e (Cook.Directed.physical T) := by
    ext x y
    rfl
  have hM : (P.pair Q).Allows (Cook.Directed.start T) M := by
    rw [Placement.Allows,he]
    exact ((one_shape (Cook.Directed.start_gate T)).openCone).relabel e e
  let R := Six.Rules.given H.identity H.ports H.adjoint
  have hpow : R.powers := fun hp hm t => allows_powers hm (powerAt_hull hp t)
  have h := Six.Rules.split_test (Six.Rules.tests_given H) hpow hM
  exact (passes_choi_iff (Marginal.split T)).mp h

omit [Nonempty D] in
private theorem split_rotate {T : Four D} (u : Bool → Rot D) (h : Marginal.Pass (Marginal.split T)) :
    Marginal.Pass (Marginal.split (rotate u T)) := by
  rw [← Directed.output_single] at h ⊢
  rw [Directed.output_rotate]
  exact pass_move h _ _ _

theorem split_of_balanced_physicalBase {T : Four D} (hb : Directed.Balanced T) (h : PhysicalBase T) :
    Marginal.Pass (Marginal.split T) := by
  obtain ⟨U,hU,hval,hP⟩ := h
  obtain ⟨u,rfl⟩ := (Invariant.covers_separate hU hb).mp hval
  apply split_rotate
  rcases hP with rfl | hP
  · intro i j k l
    simp [Marginal.split,Marginal.lhs,Marginal.rhs,Marginal.first,Marginal.second,Marginal.joint]
  · exact split_of_physical hP

end Holant.Bouquet

namespace Holant.Many
open Cook.Directed Pauli
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- It suffices to close the weaker physical bouquet locus in the Zariski
topology to transfer the packed-graph positive tests. -/
theorem whole_of_directed_of_physicalBase_hull {F : Alphabet D}
    (closed : Interpolation.hull {V : Four D | Bouquet.PhysicalBase V} =
      {V | Bouquet.PhysicalBase V}) (hF : Directed.Passes F) : Whole F := by
  apply whole_of_spot
  intro G R i Y _ Q M hM
  classical
  by_contra h
  obtain ⟨N,hN,href,hfail⟩ := spot_positive_failure R.balanced i Q hM h
  have hbase := openCone_orderedFour_hull hF R.limit hN (spotPairSlots D i)
  have hull : orderedFour (spotPairSlots D i) (((spot D i).pair (spot D i)).encode N) ∈
      Interpolation.hull {V : Four D | Bouquet.PhysicalBase V} := Interpolation.hull_mono
    (fun _ h => Bouquet.physicalBase_of_passesBase h) hbase
  rw [closed] at hull
  exact hfail (Bouquet.split_of_balanced_physicalBase (Directed.reflected_balanced href) hull)

end Holant.Many

import Holant.RankPhysical
import Holant.ChannelImage

/-! The abstract and physical coordinates of a compressed wire. Each
join cancels exactly. The two change-of-coordinate matrices need only
lie in the cone of the original monoid. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix Channel.Register
variable {D : Type} [Fintype D] [DecidableEq D]
variable {R : Submonoid (Mat D)} {P Q A B V : Mat D}
variable {K : IntermediateField ℚ ℂ}

def enlarge (R : Submonoid (Mat D)) (A : Mat D) : Submonoid (Mat D) :=
  Submonoid.closure (insert A (R : Set (Mat D)))

theorem le_enlarge (R : Submonoid (Mat D)) (A : Mat D) : R ≤ enlarge R A :=
  fun _ h => Submonoid.subset_closure (Or.inr h : _ ∈ insert A (R : Set (Mat D)))

theorem mem_enlarge (R : Submonoid (Mat D)) (A : Mat D) : A ∈ enlarge R A :=
  Submonoid.subset_closure (Set.mem_insert _ _)

theorem products_mem {l : List (Mat D)} (hl : ∀ M ∈ l, M ∈ R)
    {X : Mat D} (hx : X ∈ products l) : X ∈ R := by
  induction l generalizing X with
  | nil =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact R.one_mem
  | cons M l ih =>
    obtain ⟨n,B,hB,rfl⟩ := hx
    exact R.mul_mem (R.pow_mem (hl M List.mem_cons_self) n)
      (ih (fun U hu => hl U (List.mem_cons_of_mem _ hu)) hB)

theorem Step.seen (h : Step (R : Set (Mat D)) V A) (hv : V ∈ R) : Seen R A := by
  obtain ⟨l,hl,hc⟩ := h
  apply cone_mono _ hc
  rintro _ ⟨⟨M,hM⟩,rfl⟩
  exact Channel.Register.seen (R.mul_mem (products_mem hl hM) hv)

theorem seen_mono {T : Submonoid (Mat D)} (he : R ≤ T) (h : Seen R A) : Seen T A := by
  apply cone_mono _ h
  rintro _ ⟨M,hm,rfl⟩
  exact seen (he hm)

theorem seen_back (ha : Seen R A) (hb : Seen (enlarge R A) B) : Seen R B := by
  apply cone_mono _ hb
  rintro _ ⟨M,hM,rfl⟩
  change M ∈ Submonoid.closure (insert A (R : Set (Mat D))) at hM
  change Seen R M
  induction hM using Submonoid.closure_induction with
  | mem a ha' =>
    rcases ha' with e|h
    · exact e.symm ▸ ha
    · exact seen h
  | one => exact seen R.one_mem
  | mul a b _ _ ih jh => exact ih.mul jh

structure Wire (R : Submonoid (Mat D)) (P Q : Mat D) where
  i : Mat D
  j : Mat D
  pi : i * P = i
  pj : P * j = j
  ji : j * i = P
  ij : i * j = Q
  ic : Seen R i
  jc : Seen R j
  ia : Alg i
  ja : Alg j

theorem wire [FiniteDimensional ℚ K] (hp : P * P = P) (ht : Through P V) (hr : V.rank = P.rank)
    (h₁ : Within K P) (h₂ : Within K Q) (h₃ : Within K V)
    (hc : Seen R P) (hc' : Seen R Q) (hv : Seen R V) (he : Q * V = V)
    (hi : ∃ H, Q = V * H) : Nonempty (Wire R P Q) := by
  let i := normal P V
  let j := P * Q
  have qi : Q * i = i := by dsimp only [i]; rw [normal,← Matrix.mul_assoc,← Matrix.mul_assoc,he]
  have ip : i * P = i := normal_right hp ht
  have alg {M : Mat D} (h : Within K M) : Alg M := by
    intro a b
    let x : K := ⟨_,h a b⟩
    exact IsAlgebraic.algHom K.val (Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨⟨i,j,ip,?_,?_,?_,Seen.normal hp hc hv ht,hc.mul hc',
    alg (within_mul (within_mul h₃ h₁) (within_inverse (within_corner h₁ h₃) ht)),
    alg (within_mul h₁ h₂)⟩⟩
  · dsimp only [j]
    rw [← Matrix.mul_assoc,hp]
  · dsimp only [j]
    rw [Matrix.mul_assoc,qi]
    exact normal_left hp ht
  · obtain ⟨H,hH⟩ := hi
    dsimp only [j]
    rw [← Matrix.mul_assoc,ip,hH,← Matrix.mul_assoc,show i * V = V from normal_fix hp ht hr.le]

end Holant.Rank

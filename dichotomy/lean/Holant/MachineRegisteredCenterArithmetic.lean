import Holant.MachineRegisteredScaledSupport
import Holant.ClassicalUniformCenterProduct

/-! Ring expressions used in the center and prefix are evaluated on the
same integral representatives and are readable over the working field. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer
open scoped Classical Kronecker

variable {D R : Type} [Fintype D] [CommSemiring R]

def rearrange (M : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R) :
    Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R :=
  fun ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩ => M ((a,b),(c,d)) ((e,f),(g,h))

def rearrangeDual (M : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R) :
    Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R :=
  fun ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩ => M ((g,h),(e,f)) ((c,d),(a,b))

def fuse (M : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R) :
    Matrix (D × D) (D × D) R := fun a b =>
  ∑ i : D,∑ j : D,M ((a.1,j),(j,a.2)) ((b.1,i),(i,b.2))

omit [Fintype D] in
theorem rearrange_complex [DecidableEq D] (M : Channel.Op ((D × D) × (D × D))) :
    rearrange M = Pauli.UniformCenter.rearrange M := rfl

theorem fuse_complex [DecidableEq D] (M : Channel.Op ((D × D) × (D × D))) :
    fuse M = Pauli.Link.fuse M := by
  ext a b
  exact (Pauli.Link.fuse_entry M a b).symm

omit [Fintype D] in
theorem rearrange_map {S : Type} [CommSemiring S] (φ : R →+* S)
    (M : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R) :
    (rearrange M).map φ = rearrange (M.map φ) := rfl

omit [Fintype D] in
theorem rearrangeDual_map {S : Type} [CommSemiring S] (φ : R →+* S)
    (M : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R) :
    (rearrangeDual M).map φ = rearrangeDual (M.map φ) := rfl

omit [Fintype D] in
theorem rearrangeDual_adjoint [DecidableEq D]
    (M : Channel.Op ((D × D) × (D × D))) :
    rearrangeDual Mᴴ = (Pauli.UniformCenter.rearrange M)ᴴ := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  rfl

theorem fuse_map {S : Type} [CommSemiring S] (φ : R →+* S)
    (M : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) R) :
    (fuse M).map φ = fuse (M.map φ) := by
  ext a b
  simp [fuse,map_sum]

variable {K : Type} [Field K] {ν : Place K}

omit [Fintype D] in
theorem along_rearrange {M : Channel.Op ((D × D) × (D × D))}
    {N : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) K}
    [DecidableEq D] (h : Along ν M N) :
    Along ν (Pauli.UniformCenter.rearrange M) (rearrange N) := by
  obtain ⟨W,hW,hN⟩ := h
  refine ⟨rearrange W,?_,?_⟩
  · rw [rearrange_map,hW,rearrange_complex]
  · rw [rearrange_map,hN]

omit [Fintype D] in
theorem along_rearrangeDual {M : Channel.Op ((D × D) × (D × D))}
    {N : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) K}
    [DecidableEq D] (h : Along ν Mᴴ N) :
    Along ν (Pauli.UniformCenter.rearrange M)ᴴ (rearrangeDual N) := by
  obtain ⟨W,hW,hN⟩ := h
  refine ⟨rearrangeDual W,?_,?_⟩
  · rw [rearrangeDual_map,hW,rearrangeDual_adjoint]
  · rw [rearrangeDual_map,hN]

theorem along_fuse {M : Channel.Op ((D × D) × (D × D))}
    {N : Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) K}
    [DecidableEq D] (h : Along ν M N) : Along ν (Pauli.Link.fuse M) (fuse N) := by
  obtain ⟨W,hW,hN⟩ := h
  refine ⟨fuse W,?_,?_⟩
  · rw [fuse_map,hW,fuse_complex]
  · rw [fuse_map,hN]

variable {X : Type} {enc : X → Word} {F : X → Type} [∀ x,Field (F x)]
  {e : Index F} (ops : e.RingOps false (fun _ => True) enc)
  {M : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (F x)}

omit [Fintype D] [(x : X) → Field (F x)] in
theorem read_rearrange (read : MatRead enc e M) :
    MatRead enc e (fun x => rearrange (M x)) := by
  rintro ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  exact read ((a,b),(c,d)) ((e,f),(g,h))

omit [Fintype D] [(x : X) → Field (F x)] in
theorem read_rearrangeDual (read : MatRead enc e M) :
    MatRead enc e (fun x => rearrangeDual (M x)) := by
  rintro ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  exact read ((g,h),(e,f)) ((c,d),(a,b))

include ops in
theorem read_fuse (read : MatRead enc e M) : MatRead enc e (fun x => fuse (M x)) := by
  intro a b
  exact ops.sum_fixed (fun i => ops.sum_fixed (fun j =>
    read ((a.1,j),(j,a.2)) ((b.1,i),(i,b.2))))

end Holant.Oracle.Chart.RegisteredArithmetic

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer
open scoped Classical MatrixOrder ComplexOrder

variable {D X : Type} [Fintype D] [DecidableEq D] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x))
  (physical : X → Channel.Op ((D × D) × (D × D)))
  (forward backward : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x))
  (readForward : MatRead enc e forward) (readBackward : MatRead enc e backward)
  (alongForward : ∀ x,Along (place x) (physical x)
    ((algebraMap (K x) (L x)).mapMatrix (forward x)))
  (alongBackward : ∀ x,Along (place x) (physical x)ᴴ
    ((algebraMap (K x) (L x)).mapMatrix (backward x)))

def numericalRangeGram (x : X) := rearrange (forward x) * rearrangeDual (backward x)

include ops readForward readBackward in
omit [DecidableEq D] in
theorem numericalRangeGram_read : MatRead enc e (numericalRangeGram forward backward) :=
  MatRead.mul ops (read_rearrange readForward) (read_rearrangeDual readBackward)

include alongForward alongBackward in
theorem numericalRangeGram_along (x : X) :
    Along (place x) (Pauli.UniformCenter.rangeGram (physical x))
      ((algebraMap (K x) (L x)).mapMatrix (numericalRangeGram forward backward x)) := by
  have h := (along_rearrange (alongForward x)).mul (along_rearrangeDual (alongBackward x))
  rw [numericalRangeGram,map_mul]
  exact h

variable (range : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x))
  (readRange : MatRead enc e range)
  (alongRange : ∀ x,Along (place x) (Pauli.UniformCenter.rangeSupport (physical x))
    ((algebraMap (K x) (L x)).mapMatrix (range x)))

def numericalCenterGram (x : X) := range x * forward x * range x

include ops readForward readRange in
omit [DecidableEq D] in
theorem numericalCenterGram_read : MatRead enc e (numericalCenterGram forward range) :=
  MatRead.mul ops (MatRead.mul ops readRange readForward) readRange

include alongForward alongRange in
theorem numericalCenterGram_along (x : X) :
    Along (place x) (Pauli.UniformCenter.centerGram (physical x))
      ((algebraMap (K x) (L x)).mapMatrix (numericalCenterGram forward range x)) := by
  have adjoint : (Pauli.UniformCenter.rangeSupport (physical x))ᴴ =
      Pauli.UniformCenter.rangeSupport (physical x) :=
    (Pauli.UniformCenter.rangeSupport_positive (physical x)).isHermitian.eq
  have h := ((alongRange x).mul (alongForward x)).mul (alongRange x)
  rw [Pauli.UniformCenter.centerGram,adjoint,numericalCenterGram,map_mul,map_mul]
  exact h

end Holant.Oracle.Chart.RegisteredArithmetic

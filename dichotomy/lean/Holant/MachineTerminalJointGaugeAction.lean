import Holant.MachineTerminalJointGauge
import Holant.MachineTerminalStandardAlgebra
import Holant.MachineRouteJointSlotVisits
import Holant.MachineRegisterGauge
import Holant.MachineTerminalPackets
import Holant.MachineTerminalTileCoordinates

/-! A single product gauge compares the coefficient table and every
registered slot action in two joint frames of the same terminal book. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical Kronecker

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U U' : Matrix D (Word A) K} {V V' : Matrix (Word A) D K}

omit [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] in
theorem kron_split (X : ∀ i,Matrix (A i) (A i) K) (i : I) :
    (kron X).submatrix (Equiv.piSplitAt i A).symm (Equiv.piSplitAt i A).symm =
      X i ⊗ₖ kron (fun j : {j // j ≠ i} => X j.val) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  let e := Equiv.piSplitAt i A
  let u := e.symm (a,x)
  let v := e.symm (b,y)
  have coord : u i = a ∧ v i = b ∧
      (∀ j : {j // j ≠ i},u j.val = x j ∧ v j.val = y j) := by
    have hu := e.apply_symm_apply (a,x)
    have hv := e.apply_symm_apply (b,y)
    exact ⟨congrArg Prod.fst hu,congrArg Prod.fst hv,
      fun j => ⟨congrFun (congrArg Prod.snd hu) j,congrFun (congrArg Prod.snd hv) j⟩⟩
  change (∏ j,X j (u j) (v j)) = X i a b * ∏ j : {j // j ≠ i},X j.val (x j) (y j)
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) (fun j => X j (u j) (v j))]
  congr 1
  · let _ : Fintype {j : I // j = i} := Subtype.fintype (fun j => j = i)
    let _ : Unique {j : I // j = i} :=
      ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.property⟩
    exact (Fintype.prod_unique (fun j : {j : I // j = i} => X j.val (u j.val) (v j.val))).trans
      (congrArg₂ (X i) coord.1 coord.2.1)
  · apply Finset.prod_congr rfl
    intro j _
    rw [(coord.2.2 j).1,(coord.2.2 j).2]

omit [∀ (i : I), Nonempty (A i)] in
theorem kron_slot_conjugate (X Z : ∀ i,Matrix (A i) (A i) K)
    (inverse : ∀ i,X i * Z i = 1) (i : I) (M : Matrix (A i) (A i) K) :
    kron X * slotMatrix i M * kron Z = slotMatrix i (X i * M * Z i) := by
  let e := Equiv.piSplitAt i A
  have eq : (kron X * slotMatrix i M * kron Z).submatrix e.symm e.symm =
      (slotMatrix i (X i * M * Z i)).submatrix e.symm e.symm := by
    rw [← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,
      ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,kron_split,kron_split]
    simp only [e,slotMatrix,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      kron_mul]
    simp only [inverse,kron_one]
  have back := congrArg (fun T => T.submatrix e e) eq
  simpa only [Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id] using back

/-- A coordinate change at one slot acts by conjugation on every
physical matrix carried by that slot. -/
theorem Fits.slot_action_change (h : Fits P Q canonicalSlot U V)
    (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0) (i : I) :
    ∃ X Z : Matrix (A i) (A i) K, X * Z = 1 ∧ Z * X = 1 ∧
      ∀ M : Matrix (A i) (A i) K,
        V' * (U * slotMatrix i M * V) * U' = slotMatrix i (X * M * Z) := by
  obtain ⟨⟨X,Z,Y,L,xz,zx,yl,_,forward,reverse⟩⟩ := h.slot_change g (canonical_locus unit) i
  refine ⟨X,Z,xz,zx,fun M => ?_⟩
  let e := Equiv.piSplitAt i A
  have eq : (V' * (U * slotMatrix i M * V) * U').submatrix e.symm e.symm =
      (slotMatrix i (X * M * Z)).submatrix e.symm e.symm := by
    rw [show V' * (U * slotMatrix i M * V) * U' =
      (V' * U) * slotMatrix i M * (V * U') by simp only [Matrix.mul_assoc]]
    rw [← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,
      ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm,forward,reverse]
    simp only [e,slotMatrix,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,yl]
  have back := congrArg (fun T => T.submatrix e e) eq
  simpa only [Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id] using back

/-- The coefficient vector and the slot conjugations are produced by
the same pair of joint frames. -/
theorem Fits.coefficient_change (h : Fits P Q canonicalSlot U V)
    (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0)
    (f : Word A → K) :
    ∃ (c : K) (X Z : ∀ i,Matrix (A i) (A i) K), c ≠ 0 ∧
      (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧
      V' *ᵥ (U *ᵥ f) = c • (kron X *ᵥ f) ∧
      (V * U') = c⁻¹ • kron Z := by
  obtain ⟨c,X,Z,hc,xz,zx,forward,back⟩ := h.product_change g (canonical_locus unit)
  refine ⟨c,X,Z,hc,xz,zx,?_,back⟩
  rw [Matrix.mulVec_mulVec,forward,Matrix.smul_mulVec]

theorem Fits.coefficient_and_slots (h : Fits P Q canonicalSlot U V)
    (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0)
    (f : Word A → K) :
    ∃ (c : K) (X Z : ∀ i,Matrix (A i) (A i) K), c ≠ 0 ∧
      (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧
      V' *ᵥ (U *ᵥ f) = c • (kron X *ᵥ f) ∧
      (∀ i (M : Matrix (A i) (A i) K),
        V' * (U * slotMatrix i M * V) * U' = slotMatrix i (X i * M * Z i)) := by
  obtain ⟨c,X,Z,hc,xz,zx,forward,back⟩ := h.product_change g (canonical_locus unit)
  refine ⟨c,X,Z,hc,xz,zx,?_,fun i M => ?_⟩
  · rw [Matrix.mulVec_mulVec,forward,Matrix.smul_mulVec]
  · rw [show V' * (U * slotMatrix i M * V) * U' =
      (V' * U) * slotMatrix i M * (V * U') by simp only [Matrix.mul_assoc],
      forward,back,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      mul_inv_cancel₀ hc,one_smul,kron_slot_conjugate X Z xz]

omit [∀ i,Nonempty (A i)] in
/-- The overlap of the two route-slot lifts is the paired action of
the same slot gauge that changes the tensor coefficients. -/
theorem Fits.routeSlot_overlap (h : Fits P Q canonicalSlot U V)
    (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0)
    (X Z : ∀ i,Matrix (A i) (A i) K)
    (_xz : ∀ i,X i * Z i = 1) (zx : ∀ i,Z i * X i = 1)
    (slot : ∀ i (M : Matrix (A i) (A i) K),
      V' * (U * slotMatrix i M * V) * U' = slotMatrix i (X i * M * Z i))
    (i : I) :
    ((g.routeSlot i (unit i)).V * (h.routeSlot i (unit i)).U = stack (X i) (Z i)) ∧
    ((h.routeSlot i (unit i)).V * (g.routeSlot i (unit i)).U = stack (Z i) (X i)) := by
  let a := h.routeSlot i (unit i)
  let b := g.routeSlot i (unit i)
  have readback : slotReadback (A:=A) (K:=K) i * slotEmbedding (A:=A) (K:=K) i = 1 := by
    rw [slotReadback,Matrix.smul_mul,slotEmbedding_gram,smul_smul,
      inv_mul_cancel₀ (unit i),one_smul]
  have forward : b.V * a.U = stack (X i) (Z i) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro f
    let M : Matrix (A i) (A i) K := fun a b => f (a,b)
    have flatM : flat M = f := by funext ⟨_,_⟩; rfl
    have eq := congrArg flat (slot i M)
    simp only [flat_stack] at eq
    rw [← slotEmbedding_flat i M] at eq
    have projected := congrArg (slotReadback (A:=A) (K:=K) i *ᵥ ·) eq
    rw [← slotEmbedding_flat i (X i * M * Z i)] at projected
    simp only [Matrix.mulVec_mulVec,flat_stack] at projected
    rw [← Matrix.mul_assoc (slotReadback (A:=A) (K:=K) i)
      (slotEmbedding (A:=A) (K:=K) i),readback,Matrix.one_mul] at projected
    simpa only [a,b,Fits.routeSlot,Matrix.mul_assoc,flatM] using projected
  have overlap : (b.V * a.U) * (a.V * b.U) = 1 := by
    calc
      _ = b.V * (a.U * a.V) * b.U := by simp only [Matrix.mul_assoc]
      _ = (b.V * b.U) * (b.V * b.U) := by
        rw [a.project.trans b.project.symm]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [b.inverse,Matrix.one_mul]
  have back : (stack (Z i) (X i)) * stack (X i) (Z i) = 1 := by
    rw [stack_mul,zx i,stack_one]
  refine ⟨forward,?_⟩
  calc
    _ = ((stack (Z i) (X i)) * stack (X i) (Z i)) * (a.V * b.U) := by rw [back,Matrix.one_mul]
    _ = stack (Z i) (X i) := by rw [← forward,Matrix.mul_assoc,overlap,Matrix.mul_one]

omit [∀ (i : I), Nonempty (A i)] in
/-- A physical packet transported through the searched route-slot lift
is exactly the packet sheared by the joint coefficient gauge. -/
theorem Fits.routeSlot_packet (h : Fits P Q canonicalSlot U V)
    (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest A i) : K) ≠ 0)
    (X Z : ∀ i,Matrix (A i) (A i) K)
    (xz : ∀ i,X i * Z i = 1) (zx : ∀ i,Z i * X i = 1)
    (slot : ∀ i (M : Matrix (A i) (A i) K),
      V' * (U * slotMatrix i M * V) * U' = slotMatrix i (X i * M * Z i))
    (i : I) {J : Type} (packet : J → Relay.Label (A i) K) (j : J) :
    (g.routeSlot i (unit i)).V *
      ((h.routeSlot i (unit i)).U * packet j * (h.routeSlot i (unit i)).V) *
        (g.routeSlot i (unit i)).U = Weyl.shear (X i) (Z i) packet j := by
  obtain ⟨forward,back⟩ := h.routeSlot_overlap g unit X Z xz zx slot i
  change _ = stack (X i) (Z i) * packet j * stack (Z i) (X i)
  rw [← forward,← back]
  simp only [Matrix.mul_assoc]

end Holant.Oracle.Chart.JointFrame

namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Matrix Oracle.Chart Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {K Ω D I : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype D]
  [Fintype I] [DecidableEq I] {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {P : Matrix D D Ω} {Q : I → Matrix (D × D) (D × D) Ω}
  {U U' : Matrix D (Word A) Ω} {V V' : Matrix (Word A) D Ω}
  {S : Source K} {e : Fin S.n} {J : Type} [Fintype J]

/-- A packet read in the searched slot frame and the site coefficient
change use one common family of local gauges. -/
theorem EdgeCertificate.of_joint_packet
    (h : Fits P Q canonicalSlot U V) (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest A i) : Ω) ≠ 0) (i : I)
    (indices : S.I e ≃ J) (letters : S.D e ≃ A i)
    (size : Fintype.card J = Fintype.card (A i) ^ 2)
    (packet : J → Relay.Label (A i) Ω) (cut : Cut packet)
    (applicable : Applicable (Fintype.card (A i)) packet)
    (read : ∀ j,(S.Q e j).map (algebraMap K Ω) =
      reframe letters (fun k => (g.routeSlot i (unit i)).V *
        ((h.routeSlot i (unit i)).U * packet k * (h.routeSlot i (unit i)).V) *
          (g.routeSlot i (unit i)).U) (indices j))
    (f : Word A → Ω) :
    EdgeCertificate S Ω e ∧
      ∃ (c : Ω) (X Z : ∀ i,Matrix (A i) (A i) Ω), c ≠ 0 ∧
        (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧
        V' *ᵥ (U *ᵥ f) = c • (kron X *ᵥ f) ∧
        (∀ j,(S.Q e j).map (algebraMap K Ω) =
          reframe letters (shear (X i) (Z i) packet) (indices j)) := by
  obtain ⟨c,X,Z,hc,xz,zx,coeff,slot⟩ := h.coefficient_and_slots g unit f
  have match_read (j : S.I e) : (S.Q e j).map (algebraMap K Ω) =
      reframe letters (shear (X i) (Z i) packet) (indices j) := by
    rw [read j]
    congr 1
    funext k
    exact h.routeSlot_packet g unit X Z xz zx slot i packet k
  exact ⟨EdgeCertificate.of_terminal_packet indices letters size cut applicable (xz i) (zx i) match_read,
    c,X,Z,hc,xz,zx,coeff,match_read⟩

/-- All retained packets and the terminal tensor use one common gauge;
the physical catalogue may have a different label type at each slot. -/
theorem joint_packet_family
    (h : Fits P Q canonicalSlot U V) (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest A i) : Ω) ≠ 0)
    {R : Type} (site : R → I) (edge : R → Fin S.n) (J : R → Type) [∀ r,Fintype (J r)]
    (indices : ∀ r,S.I (edge r) ≃ J r) (letters : ∀ r,S.D (edge r) ≃ A (site r))
    (size : ∀ r,Fintype.card (J r) = Fintype.card (A (site r)) ^ 2)
    (packet : ∀ r,J r → Relay.Label (A (site r)) Ω)
    (cut : ∀ r,Cut (packet r)) (applicable : ∀ r,Applicable (Fintype.card (A (site r))) (packet r))
    (read : ∀ r j,(S.Q (edge r) j).map (algebraMap K Ω) =
      reframe (letters r) (fun k => (g.routeSlot (site r) (unit (site r))).V *
        ((h.routeSlot (site r) (unit (site r))).U * packet r k * (h.routeSlot (site r) (unit (site r))).V) *
          (g.routeSlot (site r) (unit (site r))).U) (indices r j))
    (f : Word A → Ω) :
    ∃ (c : Ω) (X Z : ∀ i,Matrix (A i) (A i) Ω), c ≠ 0 ∧
      (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧
      V' *ᵥ (U *ᵥ f) = c • (kron X *ᵥ f) ∧
      (∀ i (M : Matrix (A i) (A i) Ω),
        V' * (U * slotMatrix i M * V) * U' = slotMatrix i (X i * M * Z i)) ∧
      (∀ r j,(S.Q (edge r) j).map (algebraMap K Ω) =
        reframe (letters r) (shear (X (site r)) (Z (site r)) (packet r)) (indices r j)) ∧
      ∀ r,EdgeCertificate S Ω (edge r) := by
  obtain ⟨c,X,Z,hc,xz,zx,coeff,slot⟩ := h.coefficient_and_slots g unit f
  have match_read (r : R) (j : S.I (edge r)) :
      (S.Q (edge r) j).map (algebraMap K Ω) =
        reframe (letters r) (shear (X (site r)) (Z (site r)) (packet r)) (indices r j) := by
    rw [read r j]
    congr 1
    funext k
    exact h.routeSlot_packet g unit X Z xz zx slot (site r) (packet r) k
  refine ⟨c,X,Z,hc,xz,zx,coeff,slot,match_read,?_⟩
  intro r
  exact EdgeCertificate.of_terminal_packet (indices r) (letters r) (size r)
    (cut r) (applicable r) (xz (site r)) (zx (site r)) (match_read r)

end Holant.Quadratic.Mixed.WeylNetwork.Source

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {K R J D : Type} [Field K] [Fintype R] [Fintype J] [Fintype D]
  {B : R → Type} {A H : J → Type} [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  [∀ j,Fintype (A j)] [∀ j,Nonempty (A j)] [∀ j,Fintype (H j)] [∀ j,Nonempty (H j)]
  {P : Matrix D D K} {Q : R ⊕ (J ⊕ J) → Matrix (D × D) (D × D) K}
  {U U' : Matrix D (Word (TileAxes B A H)) K}
  {V V' : Matrix (Word (TileAxes B A H)) D K}

local instance tileAxes_nonempty (i : R ⊕ (J ⊕ J)) : Nonempty (TileAxes B A H i) := by
  rcases i with i|j|j
  · exact inferInstanceAs (Nonempty (B i))
  · exact inferInstanceAs (Nonempty (A j))
  · exact inferInstanceAs (Nonempty (H j))

omit [∀ i,Nonempty (B i)] [∀ j,Nonempty (A j)] [∀ j,Nonempty (H j)] in
theorem tile_read_of_joint_gauge
    (X : ∀ i,Matrix (TileAxes B A H i) (TileAxes B A H i) K)
    (c : K) (f g : Word (TileAxes B A H) → K)
    (a : (∀ i,B i) → (∀ j,A j) → (∀ j,H j) → K)
    (source : ∀ r x y,f (tileWord r x y) = a r x y)
    (gauge : g = c • (kron X *ᵥ f)) :
    ∀ r x y,g (tileWord r x y) = c *
      tileChange (fun i => X (.inl i)) (fun j => X (.inr (.inl j)))
        (fun j => X (.inr (.inr j))) a r x y := by
  intro r x y
  have eq := congrFun gauge (tileWord r x y)
  have ident : f = fun z => a (tileWords z).1 (tileWords z).2.1 (tileWords z).2.2 := by
    funext z
    obtain ⟨⟨r,x,y⟩,rfl⟩ := tileWords.symm.surjective z
    exact source r x y
  rw [ident] at eq
  have axes : X = tileMatrices (fun i => X (.inl i)) (fun j => X (.inr (.inl j)))
      (fun j => X (.inr (.inr j))) := by
    funext i
    rcases i with i|i|i <;> rfl
  rw [Pi.smul_apply,smul_eq_mul,axes] at eq
  exact eq.trans (congrArg (c * ·) (tileChange_kron
    (fun i => X (.inl i)) (fun j => X (.inr (.inl j))) (fun j => X (.inr (.inr j))) a r x y))

/-- One tensor-frame comparison gives both the tile coefficient
factorization and the slot gauges used by its registered packets. -/
theorem Fits.tile_factorization (h : Fits P Q canonicalSlot U V)
    (g : Fits P Q canonicalSlot U' V')
    (unit : ∀ i,(Fintype.card (Rest (TileAxes B A H) i) : K) ≠ 0)
    (f : Word (TileAxes B A H) → K)
    (a : (∀ i,B i) → (∀ j,A j) → (∀ j,H j) → K)
    (source : ∀ r x y,f (tileWord r x y) = a r x y) :
    ∃ (c : K) (X Z : ∀ i,Matrix (TileAxes B A H i) (TileAxes B A H i) K),
      c ≠ 0 ∧ (∀ i,X i * Z i = 1) ∧ (∀ i,Z i * X i = 1) ∧
      (∀ r x y,(V' *ᵥ (U *ᵥ f)) (tileWord r x y) = c *
        tileChange (fun i => X (.inl i)) (fun j => X (.inr (.inl j)))
          (fun j => X (.inr (.inr j))) a r x y) ∧
      (∀ i (M : Matrix (TileAxes B A H i) (TileAxes B A H i) K),
        V' * (U * slotMatrix i M * V) * U' = slotMatrix i (X i * M * Z i)) := by
  obtain ⟨c,X,Z,hc,xz,zx,coeff,slots⟩ := h.coefficient_and_slots g unit f
  refine ⟨c,X,Z,hc,xz,zx,?_,slots⟩
  exact tile_read_of_joint_gauge X c f (V' *ᵥ (U *ᵥ f)) a source coeff

end Holant.Oracle.Chart.JointFrame

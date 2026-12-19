import Holant.BouquetGaugeCone
import Holant.BouquetGaugeRanks
import Holant.BouquetAlgebraicPass

/-! The original single-wire rank strata transform equivariantly when the
paired frame changes. Reversing the orientation of a logical wire uses
the transpose inverse on that wire. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Cook.Directed Channel Matrix Interpolation Channel.Filtration
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

omit [Nonempty D] in
private def dualUnit (A : (Channel.Op D)ˣ) : (Channel.Op D)ˣ where
  val := A.invᵀ
  inv := A.valᵀ
  val_inv := by rw [← Matrix.transpose_mul,A.val_inv,Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul,A.inv_val,Matrix.transpose_one]

omit [Nonempty D] in
private def spotGroup (g : Physical.Group ℂ Bool D) (i : Bool × Bool) :
    Physical.Group ℂ Bool D := fun _ => if i.2 then dualUnit (g i.1) else g i.1

omit [Nonempty D] in
private theorem spotGroup_inv (g : Physical.Group ℂ Bool D) (i : Bool × Bool) :
    spotGroup g⁻¹ i = (spotGroup g i)⁻¹ := by
  funext c
  rcases i with ⟨d,_|_⟩
  · rfl
  · exact Units.ext rfl

private abbrev spotPair (i : Bool × Bool) := (Many.spot D i).pair (Many.spot D i)

omit [Fintype D] [Nonempty D] in
private def logicalBoundary (i : Bool × Bool) : ((Σ c, (spotPair (D := D) i).bundle.port c) × Bool) ≃ Port :=
  (Many.spotPairSlots D i).prodCongr
    ⟨fun s => s ^^ i.2,fun s => s ^^ i.2,fun _ => by simp,fun _ => by simp⟩

omit [Nonempty D] [Fintype D] [DecidableEq D] in
private theorem fourOfGate_decode (i : Bool × Bool) (F : Gate (spotPair (D := D) i).bundle D) :
    Many.fourOfGate ((spotPair i).decode F) = Many.blockTable (logicalBoundary i) F := by
  funext t
  rcases i with ⟨c,b⟩
  change F
      (Cook.Directed.flip (spotPair (c,b)).sign ((spotPair (c,b)).basis.symm (t (false,false),t (true,false)))
        ((spotPair (c,b)).basis.symm (t (false,true),t (true,true))))
      (Cook.Directed.flip (spotPair (c,b)).sign ((spotPair (c,b)).basis.symm (t (false,true),t (true,true)))
        ((spotPair (c,b)).basis.symm (t (false,false),t (true,false)))) = _
  apply congrArg₂ F <;> funext d p <;>
    rcases p with ⟨⟨⟩,h⟩ | ⟨⟨⟩,h⟩ <;> cases h <;> cases b <;> rfl

omit [Nonempty D] [Fintype D] [DecidableEq D] in
private theorem read_boundary {B : Bundle Bool} (z : ((Σ c, B.port c) × Bool) → D) :
    Many.blockBoundary (fun c p => z (⟨c,p⟩,false)) (fun c p => z (⟨c,p⟩,true)) = z := by
  funext q
  rcases q with ⟨⟨c,p⟩,_|_⟩ <;> rfl

omit [Nonempty D] in
private theorem fourOfGate_frame (g : Physical.Group ℂ Bool D) (i : Bool × Bool)
    (F : Gate (spotPair (D := D) i).bundle D) :
    Many.fourOfGate ((spotPair i).decode (frameGate g F)) =
      Packed.act (spotGroup g i) (Many.fourOfGate ((spotPair i).decode F)) := by
  rw [fourOfGate_decode, fourOfGate_decode]
  funext t
  let q := logicalBoundary (D := D) i
  let e := q.arrowCongr (Equiv.refl D)
  unfold Many.blockTable frameGate Packed.act
  simp only [Matrix.of_apply]
  apply Fintype.sum_equiv e
  intro z
  have hF : Many.blockTable q F (e z) =
      F (fun c p => z (⟨c,p⟩,false)) (fun c p => z (⟨c,p⟩,true)) := by
    apply congrArg₂ F <;> funext c p <;>
      change z (q.symm (q _)) = _ <;> rw [Equiv.symm_apply_apply]
  have hk : Packed.kernel (fun j => g j.1) (t ∘ q) z = Packed.kernel (spotGroup g i) t (e z) := by
    unfold Packed.kernel
    refine Fintype.prod_equiv q _ _ ?_
    rintro ⟨⟨c,p⟩,s⟩
    rcases i with ⟨d,b⟩
    have hc : c = d := by
      rcases p with ⟨_,h⟩ | ⟨_,h⟩ <;> exact h.symm
    subst c
    change Channel.Filtration.Fiber.entry (g d) s _ _ =
      Channel.Filtration.Fiber.entry (spotGroup g (d,b) (q (⟨d,p⟩,s)).1) (q (⟨d,p⟩,s)).2
        (t (q (⟨d,p⟩,s))) (z (q.symm (q (⟨d,p⟩,s))))
    rw [Equiv.symm_apply_apply]
    cases b <;> cases s <;> rfl
  have hq := congrArg (fun u => Packed.kernel (fun j => g j.1) u z) (read_boundary (t ∘ q))
  exact congrArg₂ (· * ·) (hq.trans hk) hF.symm

omit [Nonempty D] in
private theorem kernel_regular (g : Physical.Group ℂ Bool D) (p : Port → D) :
    Regular (fun T : Four D => Packed.act g T p) :=
  Regular.sum fun q => (Regular.const _).mul (Regular.var q)

omit [Nonempty D] in
private theorem act_hull (g : Physical.Group ℂ Bool D) (S : Set (Four D)) :
    hull (Packed.act g '' S) = Packed.act g '' hull S := by
  apply Set.Subset.antisymm
  · intro T hT
    have h : Packed.act g⁻¹ T ∈ hull S := by
      apply hull_substitution (kernel_regular g⁻¹) _ hT
      rintro _ ⟨V,hV,rfl⟩
      simpa [← Packed.act_mul,Packed.act_one] using subset_hull S hV
    exact ⟨_,h,by rw [← Packed.act_mul,mul_inv_cancel,Packed.act_one]⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact hull_substitution (kernel_regular g) (fun V hV => subset_hull _ ⟨V,hV,rfl⟩) hT

theorem noRankLoss_act (g : Physical.Group ℂ Bool D) (S : Set (Four D)) :
    NoFourPortRankLoss (Packed.act g '' S) ↔ NoFourPortRankLoss S := by
  have hinj : Function.Injective (Packed.act g) := by
    intro x y h
    have he := congrArg (Packed.act g⁻¹) h
    simpa only [← Packed.act_mul,inv_mul_cancel,Packed.act_one] using he
  have he (r : ℕ × ℕ × ℕ) :
      fourPortStratum (Packed.act g '' S) r = Packed.act g '' fourPortStratum S r := by
    ext V
    constructor
    · rintro ⟨⟨T,hT,rfl⟩,hr⟩
      exact ⟨T,⟨hT,(fourPortRanks_act g T).symm.trans hr⟩,rfl⟩
    · rintro ⟨T,⟨hT,hr⟩,rfl⟩
      exact ⟨⟨T,hT,rfl⟩,(fourPortRanks_act g T).trans hr⟩
  simp only [NoFourPortRankLoss,he,act_hull,Set.disjoint_image_iff hinj]

omit [Nonempty D] in
theorem wireOutputs_act (g : Physical.Group ℂ Bool D) (i : Bool × Bool) (T : Four D) :
    Many.singleWireOutputs (start (Packed.act g T)) i =
      Packed.act (spotGroup g i) '' Many.singleWireOutputs (start T) i := by
  let P := spotPair (D := D) i
  ext V
  constructor
  · rintro ⟨M,hM,rfl⟩
    let F := frameGate g⁻¹ (P.encode M)
    let N := P.decode F
    have hF : OpenCone (start T) P.bundle F := by
      have hF' := (openCone_frame_iff g⁻¹ (Packed.act g T) (P.encode M)).mpr hM
      rwa [← Packed.act_mul,inv_mul_cancel,Packed.act_one] at hF'
    have hN : P.Allows (start T) N := by
      change P.Allows (start T) (P.decode F)
      rw [Placement.Allows,P.encode_decode]
      exact hF
    refine ⟨Many.fourOfGate N, ⟨N,hN,rfl⟩,?_⟩
    change Packed.act (spotGroup g i) (Many.fourOfGate (P.decode (frameGate g⁻¹ (P.encode M)))) =
      Many.fourOfGate M
    rw [fourOfGate_frame,spotGroup_inv,P.decode_encode,← Packed.act_mul,mul_inv_cancel,Packed.act_one]
  · rintro ⟨_,⟨M,hM,rfl⟩,rfl⟩
    let F := frameGate g (P.encode M)
    let N := P.decode F
    have hF : OpenCone (start (Packed.act g T)) P.bundle F :=
      (openCone_frame_iff g T _).mpr hM
    have hN : P.Allows (start (Packed.act g T)) N := by
      change P.Allows (start (Packed.act g T)) (P.decode F)
      rw [Placement.Allows,P.encode_decode]
      exact hF
    refine ⟨N,hN,?_⟩
    change Many.fourOfGate (P.decode (frameGate g (P.encode M))) =
      Packed.act (spotGroup g i) (Many.fourOfGate M)
    rw [fourOfGate_frame,P.decode_encode]

theorem algebraicPass_act (g : Physical.Group ℂ Bool D) (T : Four D) :
    AlgebraicPass (Packed.act g T) ↔ AlgebraicPass T := by
  simp only [AlgebraicPass,wireOutputs_act,noRankLoss_act]

end Holant.Bouquet

import Holant.BouquetBlockWiring
import Holant.BouquetFieldRepresentative
import Holant.DescentNear
import Holant.Frame
import Holant.ShapeStar

/-! In an ordinary diagram a paired change of basis cancels across each
internal edge. The surviving frame is carried by its free incidences. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Bouquet
open Cook.Directed Matrix Channel.Filtration Holant.Interpolation
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D]

private def tableFrame (g : Bool → Gauge D) (s : Directed.Site)
    (i : Fin (Directed.arity s)) : D → D → ℂ :=
  Gauge.kernel g (Directed.color s i)

private theorem weight_frame (g : Bool → Gauge D) (T : Four D) (s : Directed.Site)
    (hs : s ≠ .tensor true) (t : Fin (Directed.arity s) → D) :
    Directed.weight (Gauge.act g T) s t =
    ∑ y, Directed.weight T s y * ∏ i, tableFrame g s i (t i) (y i) := by
  cases s with
  | tensor b =>
    cases b
    · change Fin 4 → D at t
      change Gauge.act g T (t ∘ Directed.order.symm) =
        ∑ y : Fin 4 → D, T (y ∘ Directed.order.symm) *
          ∏ i : Fin 4, Gauge.kernel g (Directed.order i) (t i) (y i)
      rw [Gauge.act]
      let e : (Port → D) ≃ (Fin 4 → D) :=
        Equiv.arrowCongr Directed.order.symm (Equiv.refl D)
      apply Fintype.sum_equiv e
      intro y
      have he : (e y) ∘ Directed.order.symm = y :=
        funext fun i => congrArg y (Directed.order.apply_symm_apply i)
      rw [he]
      congr 1
      exact (Directed.order.prod_comp (fun i => Gauge.kernel g i ((t ∘ Directed.order.symm) i) (y i))).symm.trans
        (Finset.prod_congr rfl fun i _ => by
          change Gauge.kernel g (Directed.order i) (t (Directed.order.symm (Directed.order i)))
            (y (Directed.order i)) = Gauge.kernel g (Directed.order i) (t i) (y (Directed.order i))
          rw [Equiv.symm_apply_apply])
    · exact (hs rfl).elim
  | wire c =>
    change Fin 2 → D at t
    let e := piFinTwoEquiv (fun _ : Fin 2 => D)
    change (if t 0 = t 1 then (1 : ℂ) else 0) =
      ∑ y : Fin 2 → D, (if y 0 = y 1 then 1 else 0) *
        ∏ i : Fin 2, tableFrame g (.wire c) i (t i) (y i)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two]
    change _ = ∑ a : D, ∑ b : D, (if a = b then 1 else 0) *
      ((g c).direct (t 0) a * (g c).dual (t 1) b)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact ((g c).pair' (t 0) (t 1)).symm

private def sectorTensor {B : Bundle Bool} (F : Gate B D) : Packed.Tensor ℂ (Σ c, B.port c) D :=
  fun t => F (fun c p => t (⟨c,p⟩,false)) (fun c p => t (⟨c,p⟩,true))

def frameGate {B : Bundle Bool} (g : Physical.Group ℂ Bool D) (F : Gate B D) : Gate B D :=
  Matrix.of fun x y => Packed.act (fun i : (Σ c, B.port c) => g i.1)
    (sectorTensor F) (Many.blockBoundary x y)

private theorem block_frame {B E : Bundle Bool} {W : Type} [Fintype W]
    (J : Block base B E W Label) (hj : ∀ w, J.label w ≠ .tensor true)
    (g : Physical.Group ℂ Bool D) (T : Four D) :
    J.value (gate (Packed.act g T)) = frameGate g (J.value (gate T)) := by
  let k := tableFrame (fun i => gaugeOfUnits (g i))
  let A := expanded J
  have paired : A.Paired k := by
    intro e i j
    let u := A.pin.symm (.inl (e,true))
    let v := A.pin.symm (.inl (e,false))
    have hu := expanded_color J u e true (A.pin.apply_symm_apply _)
    have hv := expanded_color J v e false (A.pin.apply_symm_apply _)
    change (∑ a, k (A.label u.1) u.2 a i * k (A.label v.1) v.2 a j) = _
    have hU : k (A.label u.1) u.2 = (gaugeOfUnits (g e.1)).dual :=
      congrArg (Gauge.kernel (fun i => gaugeOfUnits (g i))) hu
    have hV : k (A.label v.1) v.2 = (gaugeOfUnits (g e.1)).direct :=
      congrArg (Gauge.kernel (fun i => gaugeOfUnits (g i))) hv
    rw [hU,hV]
    calc
      _ = ∑ a, (gaugeOfUnits (g e.1)).direct a j * (gaugeOfUnits (g e.1)).dual a i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by simpa only [eq_comm] using (gaugeOfUnits (g e.1)).pair j i
  have outer (b : (Σ c, B.port c) × Bool) :
      A.outside k b = Gauge.kernel (fun i => gaugeOfUnits (g i)) (b.1.1,b.2) := by
    let v := A.pin.symm (.inr b)
    have h := expanded_color_open J v b.1 b.2 (A.pin.apply_symm_apply _)
    exact congrArg (Gauge.kernel (fun i => gaugeOfUnits (g i))) h
  ext x y
  rw [← expanded_eval, ← act_gaugeOfUnits]
  have he (s : Directed.Site) (t : Fin (Directed.arity s) → D) (hs : s ≠ .tensor true) :=
    weight_frame (fun i => gaugeOfUnits (g i)) T s hs t
  let f (s : Directed.Site) (x : Fin (Directed.arity s) → D) :=
    ∑ y, Directed.weight T s y * ∏ j, k s j (x j) (y j)
  have hleft :
      A.eval (Directed.weight (Gauge.act (fun i => gaugeOfUnits (g i)) T)) (Many.blockBoundary x y) =
        A.eval f (Many.blockBoundary x y) := by
    unfold Wiring.eval Wiring.term
    exact Finset.sum_congr rfl fun z _ =>
      Finset.prod_congr rfl fun w _ => he _ _ (expanded_primal J hj w)
  rw [hleft, show A.eval f (Many.blockBoundary x y) = _ from A.frames k paired (Directed.weight T) _]
  unfold frameGate Packed.act
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro z _
  have hb : Many.blockBoundary (fun c p => z (⟨c,p⟩,false))
      (fun c p => z (⟨c,p⟩,true)) = z :=
    funext fun ⟨q,b⟩ => by cases b <;> rfl
  have hv : A.eval (Directed.weight T) z = sectorTensor (J.value (gate T)) z := by
    rw [← hb, expanded_eval]
    rfl
  rw [hv, mul_comm (sectorTensor (J.value (gate T)) z)]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  rw [outer]
  rcases b with ⟨q,b⟩
  cases b <;> rfl

theorem shape_frame {B : Bundle Bool} (g : Physical.Group ℂ Bool D) (T : Four D) {F : Gate B D}
    (h : Shape (Cook.Directed.start T) B F) :
    Shape (Cook.Directed.start (Packed.act g T)) B (frameGate g F) := by
  obtain ⟨W,hW,E,J,hJ,hF⟩ := h
  rw [← hF]
  let l (b : Bool) : Label := if b then .tensor false else .identity
  have e (U : Four D) (b : Bool) : gate U (l b) = padded U b := by cases b <;> rfl
  choose b hb using hJ
  let A : Block base B E W Label := ⟨l ∘ b,J.entry,J.exit⟩
  have hA : A.value (gate T) = J.value id := by
    have ha : gate T ∘ A.label = J.label := funext fun w => (e T (b w)).trans (hb w)
    exact congrArg (fun z => (Block.mk z J.entry J.exit).value id) ha
  let V : Block base B E W (Gate base D) := ⟨gate (Packed.act g T) ∘ A.label,A.entry,A.exit⟩
  refine ⟨W,hW,E,V,fun w => ⟨b w,(e _ (b w)).symm⟩,?_⟩
  change A.value (gate (Packed.act g T)) = frameGate g (J.value id)
  rw [block_frame A (fun w => by change l (b w) ≠ _; cases b w <;> simp [l]) g T,hA]

private theorem sectorTensor_frameGate {B : Bundle Bool} (g : Physical.Group ℂ Bool D)
    (F : Gate B D) : sectorTensor (frameGate g F) =
      Packed.act (fun i : (Σ c, B.port c) => g i.1) (sectorTensor F) := by
  funext t
  apply congrArg (Packed.act _ _)
  funext z
  obtain ⟨p,b⟩ := z
  cases b <;> rfl

theorem frameGate_inv {B : Bundle Bool} (g : Physical.Group ℂ Bool D) (F : Gate B D) :
    frameGate g⁻¹ (frameGate g F) = F := by
  ext x y
  change Packed.act (fun i : (Σ c, B.port c) => (g i.1)⁻¹) (sectorTensor (frameGate g F))
    (Many.blockBoundary x y) = F x y
  rw [sectorTensor_frameGate, ← Packed.act_mul,
    show (fun i : (Σ c, B.port c) => (g i.1)⁻¹) * (fun i => g i.1) = 1 from
      funext fun i => inv_mul_cancel (g i.1), Packed.act_one]
  rfl

theorem openCone_frame {B : Bundle Bool} (g : Physical.Group ℂ Bool D) (T : Four D) {F : Gate B D}
    (h : OpenCone (Cook.Directed.start T) B F) :
    OpenCone (Cook.Directed.start (Packed.act g T)) B (frameGate g F) := by
  let f (u : State B D × State B D → ℂ) := tab (frameGate g (mat u))
  change f (tab F) ∈ cone _
  refine cone_substitution (f := f) (S := tab '' {U | Shape (Cook.Directed.start T) B U}) ?_ ?_ ?_ h
  · intro p
    change Regular (fun u => ∑ w : Packed.Word (Σ c, B.port c) D,
      Packed.kernel (fun i => g i.1) (Many.blockBoundary p.1 p.2) w *
        u (fun c q => w (⟨c,q⟩,false), fun c q => w (⟨c,q⟩,true)))
    exact Regular.sum fun w => (Regular.const _).mul (Regular.var _)
  · intro u _ a
    refine ⟨a,?_⟩
    funext p
    change Packed.act (fun i : (Σ c, B.port c) => g i.1) (a • sectorTensor (mat u))
      (Many.blockBoundary p.1 p.2) = _
    rw [Packed.act_const]
    rfl
  · rintro _ ⟨U,hU,rfl⟩
    exact (shape_frame g T hU).openCone

theorem openCone_frame_iff {B : Bundle Bool} (g : Physical.Group ℂ Bool D) (T : Four D)
    (F : Gate B D) : OpenCone (Cook.Directed.start (Packed.act g T)) B (frameGate g F) ↔
      OpenCone (Cook.Directed.start T) B F := by
  refine ⟨fun h => ?_, openCone_frame g T⟩
  simpa only [frameGate_inv, ← Packed.act_mul, inv_mul_cancel, Packed.act_one] using
    openCone_frame g⁻¹ (Packed.act g T) h

end Holant.Bouquet

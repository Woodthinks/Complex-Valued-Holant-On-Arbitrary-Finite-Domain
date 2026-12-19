import Holant.PackedTerminalSectors
import Holant.MachineTerminalSectorFrames
import Holant.MachineTerminalCanonicalSlots

/-! Compare local coefficients in the numerical joint terminal frame and
in a geometric frame of the same wire support. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {D C W K : Type} [Fintype D] [Fintype C] [Fintype W] [Field K]
  {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool) {A B : C → Type}
  [∀ e,Fintype (A e)] [∀ e,Fintype (B e)]
  (U : ∀ e, Matrix D (A e) K) (V : ∀ e, Matrix (A e) D K)
  (Y : ∀ e, Matrix D (B e) K) (Z : ∀ e, Matrix (B e) D K)

def activeChange (v : W) (i : I v) : Matrix (B (edge pin v i)) (A (edge pin v i)) K :=
  let e := edge pin v i
  if dual pin v i then (V e * Y e)ᵀ else Z e * U e

omit [Fintype C] [Fintype W] in
theorem compressActive_change (P : C → Matrix D D K)
    (uv : ∀ e,U e * V e = P e) (vu : ∀ e,V e * U e = 1)
    (yz : ∀ e,Y e * Z e = P e) (zy : ∀ e,Z e * Y e = 1)
    (f : Input K D I) (v : W) :
    compressActive pin Y Z f v = kron (activeChange pin U V Y Z v) *ᵥ compressActive pin U V f v := by
  have entry (i : I v) : incidenceWrite pin Y Z v i =
      activeChange pin U V Y Z v i * incidenceWrite pin U V v i := by
    let e := edge pin v i
    have compared := paired_frame_compare (uv e) (vu e) (yz e) (zy e)
    unfold incidenceWrite activeChange
    by_cases side : dual pin v i = true
    · simp only [ite_eq_left side]
      rw [← Matrix.transpose_mul,compared.2.2.1]
    · simp only [ite_eq_right side]
      exact compared.2.2.2.symm
  unfold compressActive
  rw [Matrix.mulVec_mulVec,kron_mul]
  rw [← funext entry]

omit [Fintype C] [Fintype W] in
theorem compressActive_of_printed (vu : ∀ e,V e * U e = 1) (f : Input K D I) (v : W)
    (m : (∀ i : I v,A (edge pin v i)) → K)
    (printed : f v = kron (incidenceRead pin U V v) *ᵥ m) :
    compressActive pin U V f v = m := by
  have pair (i : I v) : incidenceWrite pin U V v i * incidenceRead pin U V v i = 1 := by
    unfold incidenceWrite incidenceRead
    split_ifs
    · rw [← Matrix.transpose_mul,vu,Matrix.transpose_one]
    · exact vu _
  rw [compressActive,printed,Matrix.mulVec_mulVec,kron_mul,funext pair,kron_one,Matrix.one_mulVec]

/-- Sector weights depend on the wire projectors. Each end of a wire may
therefore be evaluated with the chart selected by a joint slot search. -/
theorem contraction_change (P : C → Matrix D D K)
    (uv : ∀ e,U e * V e = P e) (vu : ∀ e,V e * U e = 1)
    (yz : ∀ e,Y e * Z e = P e) (zy : ∀ e,Z e * Y e = 1) (f : Input K D I) :
    (∑ x : ∀ e,A e, ∏ v,compressActive pin U V f v (fun i => x (edge pin v i))) =
    (∑ y : ∀ e,B e, ∏ v,compressActive pin Y Z f v (fun i => y (edge pin v i))) := by
  let R (e : C) := V e * Y e
  let T (e : C) := Z e * U e
  have cmp (e : C) := paired_frame_compare (uv e) (vu e) (yz e) (zy e)
  have fix (v : W) (i : I v) : incidenceRead pin R T v i * incidenceWrite pin R T v i = 1 := by
    unfold incidenceRead incidenceWrite R T
    split
    · rw [← Matrix.transpose_mul,(cmp _).1,Matrix.transpose_one]
    · exact (cmp _).1
  have table : compressActive pin Y Z f = compressActive pin R T (compressActive pin U V f) := by
    funext v
    exact compressActive_change pin U V Y Z P uv vu yz zy f v
  rw [table]
  exact contraction_active_frames pin R T (compressActive pin U V f)
    (fun e => (cmp e).2.1) (fun v i x => by rw [fix,Matrix.one_mulVec])

end Holant.Channel.Filtration.Physical

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart Oracle.Chart.Weyl JointFrame
open scoped Classical

variable {D C W K : Type} [Fintype D] [Fintype C] [Fintype W] [Field K]
  {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool)
  {J : C → Type} [∀ e,Fintype (J e)] {A : ∀ e,J e → Type}
  [∀ e j,Fintype (A e j)] [∀ e j,Nonempty (A e j)]
  {P : C → Matrix D D K} {Q : ∀ e,J e → Matrix (D × D) (D × D) K}
  {U Y : ∀ e,Matrix D (JointFrame.Word (A e)) K} {V Z : ∀ e,Matrix (JointFrame.Word (A e)) D K}

omit [Fintype C] [Fintype W] in
/-- A pair of joint fits gives one nonzero scalar per wire and exact slot
gauges. The scalar at a site is the product of the oriented wire scalars. -/
theorem compressActive_joint (old : ∀ e,JointFrame.Fits (P e) (Q e) canonicalSlot (U e) (V e))
    (new : ∀ e,JointFrame.Fits (P e) (Q e) canonicalSlot (Y e) (Z e))
    (unit : ∀ e i,(Fintype.card (Rest (A e) i) : K) ≠ 0) :
    ∃ (c : C → K) (X R : ∀ e i,Matrix (A e i) (A e i) K),
      (∀ e,c e ≠ 0) ∧ (∀ e i,X e i * R e i = 1) ∧ (∀ e i,R e i * X e i = 1) ∧
      ∀ f : Input K D I, ∀ v,
        compressActive pin Y Z f v =
          (∏ i : I v, if dual pin v i then (c (edge pin v i))⁻¹ else c (edge pin v i)) •
            (kron (fun i : I v => kron (fun j : J (edge pin v i) =>
              if dual pin v i then (R (edge pin v i) j)ᵀ else X (edge pin v i) j)) *ᵥ
              compressActive pin U V f v) := by
  choose c X R live xy yx go back using fun e =>
    (old e).product_change (new e) (canonical_locus (unit e))
  refine ⟨c,X,R,live,xy,yx,?_⟩
  intro f v
  have h := compressActive_change pin U V Y Z P (fun e => (old e).project)
    (fun e => ((old e).inverse.trans (by ext a b; simp only [Matrix.one_apply]; split <;> simp [*]))) (fun e => (new e).project) (fun e => ((new e).inverse.trans (by ext a b; simp only [Matrix.one_apply]; split <;> simp [*]))) f v
  rw [h]
  let scale (i : I v) := if dual pin v i then (c (edge pin v i))⁻¹ else c (edge pin v i)
  let axis (i : I v) (j : J (edge pin v i)) :=
    if dual pin v i then (R (edge pin v i) j)ᵀ else X (edge pin v i) j
  have entry (i : I v) : activeChange pin U V Y Z v i = scale i • kron (axis i) := by
    unfold activeChange scale axis
    by_cases s : dual pin v i = true
    · simp only [ite_eq_left s,back,Matrix.transpose_smul]
      ext a b
      rfl
    · simp only [ite_eq_right s,go]
  rw [funext entry]
  have hs : kron (fun i => scale i • kron (axis i)) = (∏ i,scale i) • kron (fun i => kron (axis i)) := by
    ext a b
    simp only [kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [hs,Matrix.smul_mulVec]

end Holant.Channel.Filtration.Physical

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Chart Physical
open scoped Classical

variable {X D : Type} [Fintype D] {S : X → Data D} {J : X → Type} [∀ x,Field (J x)]
  {n : ℕ} {P : ∀ a : HeadRequest S, Fin n → Matrix D D (J a.1)}
  {enc : HeadRequest S → Word} {l : Oracle.Index (fun a : HeadRequest S => J a.1)}

theorem terminalSectorValue_change (F G : SectorFrames enc l P)
    (x : X) (φ : (S x).K →+* J x) (q : (S x).C → Fin n) :
    (S x).terminalSectorValue φ (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) q =
    (S x).terminalSectorValue φ (fun e => G.U ⟨x,e⟩) (fun e => G.V ⟨x,e⟩) q := by
  unfold terminalSectorValue terminalSectorTable
  refine Physical.contraction_change (D := D) (K := J x)
    (A := fun e => SectorCarrier (F.size ⟨x,e⟩ (q e)))
    (B := fun e => SectorCarrier (G.size ⟨x,e⟩ (q e))) (S x).pin (fun e => F.U ⟨x,e⟩ (q e)) (fun e => F.V ⟨x,e⟩ (q e))
    (fun e => G.U ⟨x,e⟩ (q e)) (fun e => G.V ⟨x,e⟩ (q e)) (fun e => P ⟨x,e⟩ (q e))
    (fun e => F.projection ⟨x,e⟩ (q e)) ?_ (fun e => G.projection ⟨x,e⟩ (q e)) ?_
    (fun v z => φ ((S x).table v z))
  · intro e
    refine (F.inverse ⟨x,e⟩ (q e)).trans ?_
    ext a b
    simp only [Matrix.one_apply]
    split <;> simp [*]
  · intro e
    refine (G.inverse ⟨x,e⟩ (q e)).trans ?_
    ext a b
    simp only [Matrix.one_apply]
    split <;> simp [*]

end Holant.Channel.Filtration.Data

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {D C W K L : Type} [Fintype D] [Fintype C] [Fintype W] [Field K] [Field L]
  {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool) {A : C → Type} [∀ e,Fintype (A e)]
  (U : ∀ e,Matrix D (A e) K) (V : ∀ e,Matrix (A e) D K) (φ : K →+* L)

omit [Fintype C] [Fintype W] [(e : C) → Fintype (A e)] in
theorem compressActive_map (f : Input K D I) (v : W) :
    (φ ∘ compressActive pin U V f v) =
      compressActive pin (fun e => (U e).map φ) (fun e => (V e).map φ)
        (fun v x => φ (f v x)) v := by
  funext y
  unfold compressActive
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,kron,Matrix.of_apply,map_prod,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold incidenceWrite
  split <;> rfl

end Holant.Channel.Filtration.Physical

namespace Holant.Channel.Filtration.Data
open Matrix Physical
open scoped Classical

variable {D K L : Type} [Fintype D] [Field K] [Field L] (s : Data D)
  (φ : s.K →+* K) (ψ : K →+* L)
  {J : s.C → Type} {B : ∀ e,J e → Type} [∀ e j,Fintype (B e j)]
  (U : ∀ e j,Matrix D (B e j) K) (V : ∀ e j,Matrix (B e j) D K)

omit [(e : s.C) → (j : J e) → Fintype (B e j)] in
theorem terminalSectorTable_map (q : ∀ e,J e) (v : s.W) :
    ψ ∘ s.terminalSectorTable φ U V q v =
      s.terminalSectorTable (ψ.comp φ) (fun e j => (U e j).map ψ)
        (fun e j => (V e j).map ψ) q v := by
  exact Physical.compressActive_map s.pin (fun e => U e (q e)) (fun e => V e (q e)) ψ
    (fun v x => φ (s.table v x)) v

theorem terminalSectorValue_map (q : ∀ e,J e) :
    ψ (s.terminalSectorValue φ U V q) =
      s.terminalSectorValue (ψ.comp φ) (fun e j => (U e j).map ψ)
        (fun e j => (V e j).map ψ) q := by
  unfold terminalSectorValue
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_prod]
  exact Finset.prod_congr rfl fun v _ =>
    congrFun (s.terminalSectorTable_map φ ψ U V q v) (fun i => x (edge s.pin v i))

end Holant.Channel.Filtration.Data

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Chart Physical
open scoped Classical

variable {X D : Type} [Fintype D] {S : X → Data D} {K L : X → Type}
  [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {enc : HeadRequest S → Word} {e : Oracle.Index (fun q : HeadRequest S => K q.1)}
  {f : Oracle.Index (fun q : HeadRequest S => L q.1)} {n : ℕ}
  {P : ∀ q : HeadRequest S,Fin n → Matrix D D (K q.1)}
  (F : SectorFrames enc e P)
  (extension : Extension.Indexed enc e f)
  (G : SectorFrames enc f (fun q j => (P q j).map (algebraMap (K q.1) (L q.1))))

include extension in
/-- Any joint frame selected after extension evaluates the original
sector with exactly the embedded scalar. -/
theorem terminalSectorValue_extend_change
    (x : X) (φ : (S x).K →+* K x) (q : (S x).C → Fin n) :
    algebraMap (K x) (L x)
      ((S x).terminalSectorValue φ (fun a => F.U ⟨x,a⟩) (fun a => F.V ⟨x,a⟩) q) =
    (S x).terminalSectorValue ((algebraMap (K x) (L x)).comp φ)
      (fun a => G.U ⟨x,a⟩) (fun a => G.V ⟨x,a⟩) q := by
  rw [(S x).terminalSectorValue_map φ (algebraMap (K x) (L x))
    (fun a => F.U ⟨x,a⟩) (fun a => F.V ⟨x,a⟩) q]
  exact terminalSectorValue_change (F.extend extension) G x
    ((algebraMap (K x) (L x)).comp φ) q

end Holant.Channel.Filtration.Data

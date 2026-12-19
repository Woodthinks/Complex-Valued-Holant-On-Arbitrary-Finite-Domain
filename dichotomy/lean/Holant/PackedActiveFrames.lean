import Holant.PackedSectorSupport
import Holant.MachineTransportIncidence
import Holant.MachineActiveImage

/-! Apply the paired frames computed from the transport projection directly
to the input contraction. The calculation takes place in the bounded
extension where the frames were recovered. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {K C W : Type} [Field K] [Fintype C] [Fintype W] {I : W → Type}
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] (pin : (Σ v, I v) ≃ C × Bool)
  {A B : C → Type} [∀ e, Fintype (A e)] [∀ e, Fintype (B e)]
  (U : ∀ e, Matrix (A e) (B e) K) (V : ∀ e, Matrix (B e) (A e) K)

def incidenceRead (v : W) (i : I v) : Matrix (A (edge pin v i)) (B (edge pin v i)) K :=
  if dual pin v i then (V _)ᵀ else U _

def incidenceWrite (v : W) (i : I v) : Matrix (B (edge pin v i)) (A (edge pin v i)) K :=
  if dual pin v i then (U _)ᵀ else V _

def compressActive (f : ∀ v, (∀ i : I v, A (edge pin v i)) → K) (v : W) :
    (∀ i : I v, B (edge pin v i)) → K :=
  kron (incidenceWrite pin U V v) *ᵥ f v

theorem contraction_active_frames (f : ∀ v, (∀ i : I v, A (edge pin v i)) → K)
    (inverse : ∀ e, V e * U e = 1)
    (fixed : ∀ v i (x : ∀ j : I v, A (edge pin v j)),
      (incidenceRead pin U V v i * incidenceWrite pin U V v i) *ᵥ
        (fun a => f v (Function.update x i a)) = (fun a => f v (Function.update x i a))) :
    (∑ x : ∀ e, A e, ∏ v, f v (fun i => x (edge pin v i))) =
      ∑ y : ∀ e, B e, ∏ v, compressActive pin U V f v (fun i => y (edge pin v i)) := by
  let M (e : C) (s : Bool) (x : A e) (y : B e) : K := if s then V e y x else U e x y
  apply contraction_frames pin M f
  · intro e i j
    have eq := congrArg (fun P : Matrix (B e) (B e) K => P j i) (inverse e)
    change (V e * U e) j i = (1 : Matrix (B e) (B e) K) j i at eq
    simpa only [M,Bool.false_eq_true,ite_false,ite_true,Matrix.mul_apply,Matrix.one_apply,mul_comm,eq_comm] using eq
  intro v x
  have he : kron (incidenceRead pin U V v) *ᵥ compressActive pin U V f v = f v := by
    rw [compressActive,Matrix.mulVec_mulVec,kron_mul]
    exact product_fixes _ _ (fixed v)
  rw [← congrFun he x]
  change (∑ y, kron (incidenceRead pin U V v) x y * compressActive pin U V f v y) = _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases side : (pin ⟨v,i⟩).2 = true
  · simp [M,incidenceRead,edge,dual,side]
    rfl
  · simp [M,incidenceRead,edge,dual,side]

end Holant.Channel.Filtration.Physical

namespace Holant.Channel.Filtration.Data
open Matrix Oracle.Chart.Weyl Physical
open scoped Classical

variable {D L : Type} [Fintype D] [Field L] (d : Data D) (θ : d.K →+* L)
  {B : d.C → Type} [∀ e, Fintype (B e)]
  (U : ∀ e, Matrix D (B e) L) (V : ∀ e, Matrix (B e) D L)

/-- A recovered active frame can be used at both physical ends before any
factorization of the local tables, with exact ground-field contraction. -/
theorem value_active_frames (P : d.C → Matrix D D d.K)
    (pairs : ∀ e, U e * V e = (P e).map θ) (inverse : ∀ e, V e * U e = 1)
    (active : ∀ v i, Oracle.Chart.Images.Range (localFlatten d.table v i)
      (if dual d.pin v i then (P (edge d.pin v i))ᵀ else P (edge d.pin v i))) :
    θ d.value = ∑ y : ∀ e, B e, ∏ v, compressActive d.pin U V (fun v x => θ (d.table v x)) v
      (fun i => y (edge d.pin v i)) := by
  change θ (∑ x : d.C → D, ∏ v, d.table v (fun i => x (edge d.pin v i))) = _
  simp only [map_sum,map_prod]
  apply contraction_active_frames d.pin U V (fun v x => θ (d.table v x)) inverse
  intro v i x
  let e := edge d.pin v i
  let t : D → d.K := fun a => d.table v (Function.update x i a)
  have hx : (if dual d.pin v i then (P e)ᵀ else P e) *ᵥ t = t :=
    congrArg (fun M : Matrix D (d.I v → D) d.K => M.col x) (active v i).acts
  have left : incidenceRead d.pin U V v i * incidenceWrite d.pin U V v i =
      (if dual d.pin v i then (P e)ᵀ else P e).map θ := by
    unfold incidenceRead incidenceWrite
    by_cases side : dual d.pin v i = true
    · rw [ite_eq_left side,ite_eq_left side,ite_eq_left side,← Matrix.transpose_mul,pairs]
      rfl
    · rw [ite_eq_right side,ite_eq_right side,ite_eq_right side,pairs]
  rw [left]
  funext a
  have h := congrArg (fun x : D → d.K => θ (x a)) hx
  simpa only [t,Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul] using h

open Oracle.Chart Oracle.Chart.Transfer
open scoped Kronecker

variable {X D A B' : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [Fintype B']
  {S : X → Data D} {L : X → Type} [∀ x, Field (L x)] [∀ x, Fintype (L x)]
  [∀ x, Fintype (S x).K] [∀ x, Algebra (S x).K (L x)]

private abbrev WireQuery (S : X → Data D) := Σ x, (S x).C

variable {enc : WireQuery S → Oracle.Word}
  {e : Oracle.Index (fun x : WireQuery S => (S x.1).K)} {f : Oracle.Index (fun x : WireQuery S => L x.1)}
  {F : ∀ x : WireQuery S, Matrix (D × A) B' (S x.1).K}
  {G : ∀ x : WireQuery S, Matrix B' (D × A) (S x.1).K}
  {P T : ∀ x : WireQuery S, Matrix D D (S x.1).K}
  {Q : ∀ x : WireQuery S, Matrix (D × D) (D × D) (S x.1).K}

/-- The same wire-search program produces paired coordinates on all input
graphs. Contracting the resulting local compressed tables gives the
original value in the search field. -/
theorem recover_active_value (r : ∀ x, Record (F x) (G x) (T x) (P x) (Q x))
    (hP : ∀ x, P x * P x = P x) (hF : ∀ x, (P x ⊗ₖ (1 : Matrix A A (S x.1).K)) * F x = F x)
    (g : Oracle.Extension.Indexed enc e f) (primal : MatRead enc e F) (active : MatRead enc e P)
    (p : X → ℕ) [∀ x, CharP (L x) (p x)] (hp : ∀ x, Fintype.card D < p x)
    (hdeg : ∀ x, ((Fintype.card D)^2).factorial ∣ Module.finrank (S x).K (L x))
    (incidences : ∀ x v i, Oracle.Chart.Images.Range (localFlatten (S x).table v i)
      (let R := P ⟨x,edge (S x).pin v i⟩
       if dual (S x).pin v i then Rᵀ else R)) :
    ∃ (s : Pieces.Located enc f (fun x => (Q x).map (algebraMap (S x.1).K (L x.1))) (Fintype.card D))
      (c : s.TensorFrames), ∀ x,
      let A (e : (S x).C) := Pieces.Located.Carrier (s.shape ⟨x,e⟩)
      let U (e : (S x).C) := c.include (s.shape ⟨x,e⟩) ⟨⟨x,e⟩,rfl⟩
      let V (e : (S x).C) := c.coordinates (s.shape ⟨x,e⟩) ⟨⟨x,e⟩,rfl⟩
      algebraMap (S x).K (L x) (S x).value = ∑ y : ∀ e, A e, ∏ v,
        compressActive (S x).pin U V (fun v z => algebraMap (S x).K (L x) ((S x).table v z)) v
          (fun i => y (edge (S x).pin v i)) := by
  have : ∀ a : WireQuery S, CharP (L a.1) ((p ∘ Sigma.fst) a) := fun a => inferInstanceAs (CharP (L a.1) (p a.1))
  obtain ⟨s,c,paired⟩ := Record.recover_frames r hP hF g primal active (p ∘ Sigma.fst)
    (fun a => hp a.1) (fun a => hdeg a.1)
  refine ⟨s,c,fun x => (S x).value_active_frames (algebraMap (S x).K (L x)) _ _
    (fun e => P ⟨x,e⟩) ?_ ?_ (incidences x)⟩
  · exact fun e => (paired (s.shape ⟨x,e⟩) ⟨⟨x,e⟩,rfl⟩).1
  · intro e
    rw [(paired (s.shape ⟨x,e⟩) ⟨⟨x,e⟩,rfl⟩).2.1]
    ext a b
    simp only [Matrix.one_apply]
    by_cases same : a = b <;> simp [same]

end Holant.Channel.Filtration.Data

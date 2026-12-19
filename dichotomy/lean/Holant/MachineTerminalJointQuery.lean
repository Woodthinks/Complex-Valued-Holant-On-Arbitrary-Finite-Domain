import Holant.MachineTerminalJointPadding

/-! Variable terminal shapes are recovered from the same slot matrices.
A single bounded extension suffices even when both shape and coordinates
depend on the input. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical Kronecker

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] {d : ℕ}
  {X : Type} {enc : X → Oracle.Word}
  {J Ω R : X → Type} [∀ x,Field (J x)] [∀ x,Field (Ω x)] [∀ x,Field (R x)]
  [∀ x,Algebra (J x) (Ω x)] [∀ x,Algebra (J x) (R x)] [∀ x,Fintype (R x)]
  {e : Index J} {f : Index R} {n : ℕ} {P : ∀ x,Matrix D D (J x)}
  {Q : ∀ x,I → Matrix (D × D) (D × D) (J x)}

def Supported (d : ℕ) (K : Type) [Field K] (P : Matrix D D K)
    (Q : I → Matrix (D × D) (D × D) K) (s : Shape I d) :=
  ∃ U V, Fits P Q (shapeSlot s) U V

theorem descend_shape (s : Shape I d) (hs : (shapeSystem (D:=D) s).Sufficient J Ω n)
    (degree : ∀ x,n ∣ Module.finrank (J x) (R x))
    (x : X) (h : Supported d (Ω x) ((P x).map (algebraMap (J x) (Ω x)))
      (fun i => (Q x i).map (algebraMap (J x) (Ω x))) s) :
    Supported d (R x) ((P x).map (algebraMap (J x) (R x)))
      (fun i => (Q x i).map (algebraMap (J x) (R x))) s := by
  obtain ⟨U,V,h⟩ := h
  let a := coefficients (P x) (Q x) (shapeSlot s)
  have solv : ∃ z,(shapeSystem (D:=D) s).Holds (algebraMap (J x) (Ω x) ∘ a) z := by
    refine ⟨entries U V,?_⟩
    simp only [a,coefficients_map,shape_map,shapeSystem]
    exact h.holds
  obtain ⟨z,hz⟩ := hs x a solv (R x) (degree x)
  simp only [a,coefficients_map,shape_map,shapeSystem] at hz
  exact ⟨_,_,(holds_iff _).mp hz⟩

structure Book (d : ℕ) (enc : X → Oracle.Word) (e : Index J)
    (P : ∀ x,Matrix D D (J x)) (Q : ∀ x,I → Matrix (D × D) (D × D) (J x)) where
  shape : X → Shape I d
  known : Tests enc shape
  U : ∀ x, Matrix D (ShapeWord (shape x)) (J x)
  V : ∀ x, Matrix (ShapeWord (shape x)) D (J x)
  fit : ∀ x,Fits (P x) (Q x) (shapeSlot (shape x)) (U x) (V x)
  left : ∀ s,MatRead (fun x : {x // shape x = s} => enc x.val) (e.pull Subtype.val)
    (fun x => (U x.val).submatrix id (Equiv.cast (congrArg ShapeWord x.property.symm)))
  right : ∀ s,MatRead (fun x : {x // shape x = s} => enc x.val) (e.pull Subtype.val)
    (fun x => (V x.val).submatrix (Equiv.cast (congrArg ShapeWord x.property.symm)) id)

theorem search (ops : e.RingOps false (fun _ => True) enc)
    (hp : MatRead enc e P) (hq : ∀ i,MatRead enc e (fun x => Q x i))
    (live : ∀ x,∃ s, Supported d (J x) (P x) (Q x) s) :
    Nonempty (Book d enc e P Q) := by
  let p := fun x => Supported d (J x) (P x) (Q x)
  have test (s) : Tests enc (fun x => p x s) := by
    let a := fun x => coefficients (P x) (Q x) (shapeSlot s)
    have read : Read enc e a := by
      rintro (⟨i,j⟩|⟨t,i,j⟩|⟨t,i,j⟩)
      · exact hp i j
      · exact hq t i j
      · exact shape_read ops s t i j
    apply ((shapeSystem (D:=D) s).feasible ops read).iff
    intro x
    exact ⟨fun ⟨z,hz⟩ => ⟨_,_,(holds_iff _).mp hz⟩,
      fun ⟨u,v,h⟩ => ⟨entries u v,h.holds⟩⟩
  obtain ⟨s,hs,ok⟩ := Known.witness p test live
  let Y := fun t => {x // s x = t}
  have each (t : Shape I d) : ∃ (U : ∀ y : Y t,Matrix D (ShapeWord t) (J y.val))
      (V : ∀ y : Y t,Matrix (ShapeWord t) D (J y.val)),
      MatRead (fun y : Y t => enc y.val) (e.pull Subtype.val) U ∧
      MatRead (fun y : Y t => enc y.val) (e.pull Subtype.val) V ∧
      ∀ y,Fits (P y.val) (Q y.val) (shapeSlot t) (U y) (V y) := by
    have orig : Computes (fun y : Y t => enc y.val) (fun y => enc y.val) := .identity _
    exact recover (ops.read Subtype.val orig) (hp.read Subtype.val orig)
      (fun i => (hq i).read Subtype.val orig) (fun i => (shape_read ops t i).read Subtype.val orig)
      (fun y => Eq.mp (congrArg (p y.val) y.property) (ok y.val))
  choose U V hU hV fit using each
  refine ⟨⟨s,hs,fun x => U (s x) ⟨x,rfl⟩,fun x => V (s x) ⟨x,rfl⟩,
    fun x => fit (s x) ⟨x,rfl⟩,?_,?_⟩⟩
  · intro t i j
    refine (hU t i j).cong ?_
    rintro ⟨x,hx⟩
    subst t
    rfl
  · intro t i j
    refine (hV t i j).cong ?_
    rintro ⟨x,hx⟩
    subst t
    rfl

theorem search_extension [∀ x,Fintype (J x)] (hs : SufficientShapes D J Ω I d n)
    (ext : Extension.Indexed enc e f) (degree : ∀ x,n ∣ Module.finrank (J x) (R x))
    (hp : MatRead enc e P) (hq : ∀ i,MatRead enc e (fun x => Q x i))
    (live : ∀ x,∃ s,Supported d (Ω x) ((P x).map (algebraMap (J x) (Ω x)))
      (fun i => (Q x i).map (algebraMap (J x) (Ω x))) s) :
    Nonempty (Book d enc f (fun x => (P x).map (algebraMap (J x) (R x)))
      (fun x i => (Q x i).map (algebraMap (J x) (R x)))) := by
  refine search ext.field (fun i j => ext.embed id _ (.identity _) (hp i j))
    (fun t i j => ext.embed id _ (.identity _) (hq t i j)) ?_
  intro x
  obtain ⟨s,h⟩ := live x
  exact ⟨s,descend_shape (P:=P) (Q:=Q) s (hs s) degree x h⟩

end Holant.Oracle.Chart.JointFrame

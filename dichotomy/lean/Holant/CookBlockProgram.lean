import Holant.CookBlock
import Holant.CookPool

/-! Directed block substitution is uniform in all old gate counts.
Every expanded incidence uses a bounded number of accesses to the
unexpanded diagram. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle

variable {C L H W D X : Type} {A B E : Bundle C} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {G : X → Net B H} {R : Presentation ℂ}

namespace Available
variable (h : Available ε ok enc G)
include h

theorem splice (c : C) {Y : Type} {code : Y → Word} (a : Y → X)
    (i : (y : Y) → Fin (G (a y)).n) (q : Y → E.port c ⊕ B.port c)
    (ha : Builds ε ok code (fun y => enc (a y)))
    (hi : Unary ε ok code (fun y => (i y).val)) (hq : Known ε ok code q) :
    Unary ε ok code (fun y => ((G (a y)).splice c (i y,q y)).1.val) ∧
    Known ε ok code (fun y => ((G (a y)).splice c (i y,q y)).2) := by
  constructor
  · apply hq.branch (fun p y => Encoding.unary
      ((G (a y)).splice (E := E) c (i y,p)).1.val)
    rintro (e|b)
    · exact hi
    · exact (h.wire c a i (fun _ => b) ha hi (.const _ b)).1
  · apply hq.bind (fun p y => ((G (a y)).splice (E := E) c (i y,p)).2)
    rintro (e|b)
    · exact Known.const _ (Sum.inl e : E.port c ⊕ B.port c)
    · exact (h.wire c a i (fun _ => b) ha hi (.const _ b)).2.map Sum.inr

variable [Fintype W] [Nonempty W]

theorem substitute (K : H → Block A B E W L) :
    Available ε ok enc (fun x => (G x).substitute K) := by
  let n := fun x => (G x).n * Fintype.card W
  let U := fun p : Range n => (Net.site (G p.1).n W).symm p.2
  let w := fun y => (U y).2
  let i := fun y => (U y).1
  have size := Unary.const (ε := ε) (ok := ok) (atIndex enc n) (Fintype.card W)
  have j := Unary.index (ε := ε) (ok := ok) enc n
  have ui : Unary ε ok (atIndex enc n) (fun y => (i y).val) := j.div size
  have z : Unary ε ok (atIndex enc n) (fun y =>
      (finProdFinEquiv.symm (show Fin ((G y.1).n * Fintype.card W) from y.2)).2.val) :=
    j.mod size
  have uw : Known ε ok (atIndex enc n) w := (Unary.asFin z).map (Fintype.equivFin W).symm
  have tag := h.label Sigma.fst i (Builds.base enc n) ui
  have ports (c : C) (p : A.port c) :
      Unary ε ok (atIndex enc n)
        (fun y => (((G y.1).substitute K).wire c (y.2,p)).1.val) ∧
      Known ε ok (atIndex enc n)
        (fun y => (((G y.1).substitute K).wire c (y.2,p)).2) := by
    let q := fun y => (K ((G y.1).label (i y))).exit c (w y,p)
    have hq : Known ε ok (atIndex enc n) q := tag.map₂ uw
      (fun l a => (K l).exit c (a,p))
    let r := fun y => (G y.1).splice (E := E) c (i y,q y)
    have sr := h.splice c Sigma.fst i q (Builds.base enc n) ui hq
    have newTag := h.label Sigma.fst (fun y => (r y).1) (Builds.base enc n) sr.1
    let u := fun y => ((K ((G y.1).label (r y).1)).entry c).symm (r y).2
    have hu : Known ε ok (atIndex enc n) u :=
      newTag.map₂ sr.2 (fun l o => ((K l).entry c).symm o)
    have e (y : Range n) : (((G y.1).substitute K).wire c (y.2,p)) =
        (Net.site (G y.1).n W ((r y).1,(u y).1),(u y).2) := by
      have eq := (G y.1).wire_sub K (i y) (w y) c p
      rw [show (i y,w y) = U y from rfl, show Net.site (G y.1).n W (U y) = y.2
        from Equiv.apply_symm_apply _ _] at eq
      exact eq
    constructor
    · apply ((hu.number (fun v => (Fintype.equivFin W v.1).val)).add (size.mul sr.1)).cong
      intro y
      rw [e y]
      rfl
    · exact (hu.map Prod.snd).cong (by intro y; rw [e y])
  exact ⟨h.order.mul (.const _ _),tag.map₂ uw (fun l a => (K l).label a),
    fun c p => (ports c p).1,fun c p => (ports c p).2⟩

end Available

variable [Fintype W] [Nonempty W] [Fintype C] [DecidableEq C] [Fintype D]

theorem Solver.substitute {T : L → Gate A D} (s : Solver ε ok R T)
    (K : H → Block A B E W L) : Solver ε ok R (fun l => (K l).value T) := by
  intro X enc G h
  exact (s _ (h.substitute K)).cong (fun x => (G x).value_substitute K T)

end Holant.Cook.Directed

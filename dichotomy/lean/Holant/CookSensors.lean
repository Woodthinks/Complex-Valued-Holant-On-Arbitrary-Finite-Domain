import Holant.CookEdges

/-! Seven product tests. The anchors are variables of the instance, so
the surviving multiplicity is the fixed number of compatible ordered pairs. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.PairModel
open scoped Classical

inductive Sensor where
  | anchorA | anchorB | anchors | diagonal | first | second | pairs
  deriving DecidableEq

instance : Fintype Sensor where
  elems := {.anchorA,.anchorB,.anchors,.diagonal,.first,.second,.pairs}
  complete c := by cases c <;> simp

variable {I : Type} {W : Matrix I I ℝ} {a b : I} (t : Task)

abbrev State (t : Task) (I : Type) := I × I × (Fin t.n → I)

def observe (W : Matrix I I ℝ) (s : State t I) : Sensor → ℝ
  | .anchorA => W s.1 s.1
  | .anchorB => W s.2.1 s.2.1
  | .anchors => W s.1 s.2.1
  | .diagonal => ∏ i, W (s.2.2 i) (s.2.2 i)
  | .first => ∏ i, W (s.2.2 i) s.1
  | .second => ∏ i, W (s.2.2 i) s.2.1
  | .pairs => ∏ e, replaced t W s.1 s.2.2 e

def request (W : Matrix I I ℝ) (a b : I) : Sensor → ℝ
  | .anchorA => W a a
  | .anchorB => W b b
  | .anchors => W a b
  | .diagonal => target t (W a a) (W b b)
  | .first => target t (W a a) (W a b)
  | .second => target t (W a b) (W b b)
  | .pairs => (target t (W a a) (W a b))^(2*t.n)

def accepted (W : Matrix I I ℝ) (a b : I) (s : State t I) :=
  ∀ c, observe t W s c = request t W a b c

theorem accepted_iff (W : Matrix I I ℝ) (a b : I) (s : State t I) :
    accepted t W a b s ↔ Match W a b s.1 s.2.1 ∧ checks t W s.1 s.2.1 s.2.2 := by
  have e (h : Match W a b s.1 s.2.1) : ∀ c,
      request t W s.1 s.2.1 c = request t W a b c := by
    intro c
    cases c <;> simp [request,h.1,h.2.1,h.2.2]
  constructor
  · intro h
    have ha : Match W a b s.1 s.2.1 := ⟨h .anchorA,h .anchorB,h .anchors⟩
    have m (c) := (h c).trans (e ha c).symm
    exact ⟨ha,⟨m .diagonal,m .first,m .second⟩,m .pairs⟩
  · rintro ⟨h,⟨d,l,r⟩,p⟩ c
    rw [← e h]
    cases c
    · rfl
    · rfl
    · rfl
    · exact d
    · exact l
    · exact r
    · exact p

def compatible (W : Matrix I I ℝ) (a b : I) (s : I × I) := Match W a b s.1 s.2

def correspondence (h : Best W a b) :
    ({s // compatible W a b s} × {σ // independent t.bad t.m σ}) ≃
      {s // accepted t W a b s} := by
  let embed := fun x : {s // compatible W a b s} × {σ // independent t.bad t.m σ} =>
    (x.1.val.1,x.1.val.2,lift x.1.val.1 x.1.val.2 x.2.val)
  have sat (x) : accepted t W a b (embed x) :=
    (accepted_iff t _ _ _ _).mpr ⟨x.1.property,(checks_iff t (h.transfer x.1.property) _).mpr
      ⟨x.2.val,x.2.property,rfl⟩⟩
  refine Equiv.ofBijective (fun x => ⟨embed x,sat x⟩) ⟨?_,?_⟩
  · rintro ⟨⟨⟨i,j⟩,hij⟩,⟨σ,hσ⟩⟩ ⟨⟨⟨k,l⟩,hkl⟩,⟨τ,hτ⟩⟩ he
    have eq : (i,j,lift i j σ) = (k,l,lift k l τ) := congrArg Subtype.val he
    obtain ⟨rfl,rfl,eg⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (lift_injective i j (h.transfer hij).dist eg))
  · rintro ⟨⟨i,j,f⟩,he⟩
    obtain ⟨hm,hc⟩ := (accepted_iff t _ _ _ _).mp he
    obtain ⟨σ,hσ,eq⟩ := (checks_iff t (h.transfer hm) f).mp hc
    exact ⟨(⟨(i,j),hm⟩,⟨σ,hσ⟩),Subtype.ext (Prod.ext rfl (Prod.ext rfl eq))⟩

variable [Fintype I]

def multiplicity (W : Matrix I I ℝ) (a b : I) := models (compatible W a b)

theorem positive (W : Matrix I I ℝ) (a b : I) : 0 < multiplicity W a b :=
  Fintype.card_pos_iff.mpr ⟨⟨(a,b),rfl,rfl,rfl⟩⟩

private theorem factor_count {U V Y : Type} [Fintype U] [Fintype V] [Fintype Y]
    {p : U → Prop} {q : V → Prop} {r : Y → Prop}
    (e : ({s // p s} × {v // q v}) ≃ {y // r y}) :
    models r = models p * models q :=
  (Fintype.card_congr e.symm).trans (Fintype.card_prod _ _)

theorem count (h : Best W a b) :
    models (accepted t W a b) = multiplicity W a b * t.eval := by
  refine (factor_count (correspondence t h)).trans ?_
  exact congrArg (fun F => multiplicity W a b * @models (Fin t.n → Bool) F
    (independent t.bad t.m)) (Subsingleton.elim _ _)

end Holant.Cook.PairModel

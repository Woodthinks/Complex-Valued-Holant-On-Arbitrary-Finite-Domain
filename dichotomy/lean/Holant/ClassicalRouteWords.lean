import Holant.ClassicalRouteCycleDisplay
import Holant.ClassicalRouteReference

/-! The physical row relation depends on the formal word, even if the
same word was obtained from different pure histories or composed with
different parenthesizations. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition VisitChoice
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

omit [DecidableEq D] in
theorem oppositeFormal_injective : Function.Injective (W.oppositeFormal he) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have hp : p = q := (show Function.Involutive N.σ from N.invol).injective
    (congrArg Sigma.fst h)
  subst q
  exact congrArg (Sigma.mk p) ((W.wireIndex he p).axis.injective (eq_of_heq (Sigma.mk.inj h).2))

omit [DecidableEq D] in
theorem finish_injective (x : W.Formal) : Function.Injective (fun j => finish x j he) := by
  intro i j h
  have e := oppositeFormal_injective h
  change (⟨⟨x.1.1,i.1⟩,i.2⟩ : W.Formal) = ⟨⟨x.1.1,j.1⟩,j.2⟩ at e
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  have eq := eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst e)).2
  change i = j at eq
  subst j
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj e).2)

variable (H : Pauli.Physical S) (hf : W.Flat f)

def VisitRelation (x y : W.Formal) (a : Labels x) (b : Labels y) (A : Map (D × D) (D × D)) : Prop :=
  ∃ (j : W.Positions x.1.1) (hn : localPosition x ≠ j) (e : finish x j he = y),
    ((letter (he := he) x j hn).rows H hf).relation a (cast (congrArg Labels e.symm) b) A

theorem visitRelation_letter (x : W.Formal) (j : W.Positions x.1.1) (hn : localPosition x ≠ j)
    {a : Labels x} {b : Labels (finish x j he)} {A : Map (D × D) (D × D)} :
    VisitRelation (he := he) H hf x (finish x j he) a b A ↔
      ((letter (he := he) x j hn).rows H hf).relation a b A := by
  constructor
  · rintro ⟨l,hl,e,h⟩
    have h' := finish_injective x e
    subst l
    exact h
  exact fun h => ⟨j,hn,rfl,h⟩

abbrev Transfer := Map (D × D) (D × D)

def WordReading (clock : ℕ → W.Formal) (k : ℕ) : ℕ → W.Point → W.Point → Transfer (D := D) → Prop
  | 0, x, y, A => x = y ∧ A = 1
  | n+1, x, y, A =>
      ∃ z B E, WordReading clock k n x z B ∧ formalAt z = clock (k+n) ∧
        formalAt y = clock (k+n+1) ∧
        VisitRelation (he := he) H hf (formalAt z) (formalAt y) (sectorAt z) (sectorAt y) E ∧ A = B*E

variable {clock : ℕ → W.Formal} {k n m : ℕ} {x y : W.Point} {A : Transfer (D := D)}

theorem wordReading_append :
    WordReading (he := he) H hf clock k (n+m) x y A ↔
      ∃ z B E, WordReading (he := he) H hf clock k n x z B ∧
        WordReading (he := he) H hf clock (k+n) m z y E ∧ A = B*E := by
  induction m generalizing y A with
  | zero =>
    simp only [Nat.add_zero]
    constructor
    · intro h
      exact ⟨y,A,1,h,⟨rfl,rfl⟩,(Matrix.mul_one _).symm⟩
    rintro ⟨z,B,E,h,⟨rfl,rfl⟩,rfl⟩
    simpa only [Matrix.mul_one] using h
  | succ m ih =>
    constructor
    · rintro ⟨u,B,E,hB,h₀,h₁,hE,rfl⟩
      obtain ⟨z,L,M,hL,hM,rfl⟩ := ih.mp hB
      refine ⟨z,L,M*E,hL,⟨u,M,E,hM,?_,?_,hE,rfl⟩,Matrix.mul_assoc _ _ _⟩
      · change formalAt u = clock (k+(n+m)) at h₀
        simpa only [Nat.add_assoc] using h₀
      change formalAt y = clock (k+(n+m)+1) at h₁
      simpa only [Nat.add_assoc] using h₁
    rintro ⟨z,L,M,hL,⟨u,B,E,hB,h₀,h₁,hE,rfl⟩,rfl⟩
    refine ⟨u,L*B,E,ih.mpr ⟨z,L,B,hL,hB,rfl⟩,?_,?_,hE,(Matrix.mul_assoc _ _ _).symm⟩
    · change formalAt u = clock (k+(n+m))
      simpa only [Nat.add_assoc] using h₀
    change formalAt y = clock (k+(n+m)+1)
    simpa only [Nat.add_assoc] using h₁

omit [DecidableEq D] in
theorem Schedule.size_pos {x y : W.Formal} (s : Schedule W he x y) : 0 < s.size := by
  induction s with
  | visit => exact Nat.one_pos
  | append _ _ h₁ h₂ => exact Nat.add_pos_left h₁ _

omit [DecidableEq D] in
theorem Schedule.follows_ends {x y : W.Formal} (s : Schedule W he x y) (h : s.follows clock k) :
    clock k = x ∧ clock (k+s.size) = y := by
  induction s generalizing k with
  | visit => exact h
  | append _ _ ih ih' =>
    exact ⟨(ih h.1).1,by simpa only [Schedule.size,Nat.add_assoc] using (ih' h.2).2⟩

theorem wordReading_end (hn : 0 < n) (h : WordReading (he := he) H hf clock k n x y A) :
    formalAt y = clock (k+n) := by
  cases n with
  | zero => omega
  | succ n => obtain ⟨_,_,_,_,_,h,_,_⟩ := h; exact h

omit [DecidableEq D] in
theorem pointAt_of_formal {y : W.Formal} (e : formalAt x = y) : ∃ a, x = pointAt y a := by
  subst y
  rcases x with ⟨p,a,i⟩
  exact ⟨a,rfl⟩

theorem Schedule.relation_of_word {x y : W.Formal} (s : Schedule W he x y) (h : s.follows clock k)
    {a : Labels x} {b : Labels y} {A : Transfer (D := D)} :
    (s.rows H hf).relation a b A ↔
      WordReading (he := he) H hf clock k s.size (pointAt x a) (pointAt y b) A := by
  induction s generalizing k A with
  | visit v i j hn =>
    rcases i with ⟨i,u⟩
    refine (visitRelation_letter H hf ⟨⟨v,i⟩,u⟩ j hn (a := a) (b := b) (A := A)).symm.trans ?_
    constructor
    · intro r
      exact ⟨_,1,A,⟨rfl,rfl⟩,by simpa only [Nat.add_zero] using h.1.symm,h.2.symm,r,
        (Matrix.one_mul _).symm⟩
    rintro ⟨z,B,E,⟨rfl,rfl⟩,_,_,r,rfl⟩
    simpa only [Matrix.one_mul] using r
  | append s t ih ih' =>
    change ((s.rows H hf).append (t.rows H hf) H (W.edgeSectors_sectors _)).relation a b A ↔ _
    rw [(s.rows H hf).append_relation (t.rows H hf) H (W.edgeSectors_sectors _),Schedule.size,
      wordReading_append H hf]
    constructor
    · rintro ⟨c,B,E,hB,hE,rfl⟩
      exact ⟨pointAt _ c,B,E,(ih h.1).mp hB,(ih' h.2).mp hE,rfl⟩
    rintro ⟨z,B,E,hB,hE,rfl⟩
    have hz := (wordReading_end H hf s.size_pos hB).trans (s.follows_ends h.1).2
    obtain ⟨j,rfl⟩ := pointAt_of_formal hz
    exact ⟨j,B,E,(ih h.1).mpr hB,(ih' h.2).mpr hE,rfl⟩

theorem Schedule.same_word {x y : W.Formal} (s t : Schedule W he x y) (h : s.size = t.size)
    (hs : s.follows clock k) (ht : t.follows clock k) : (s.rows H hf).relation = (t.rows H hf).relation := by
  funext i j A
  rw [s.relation_of_word H hf hs,t.relation_of_word H hf ht,h]

end Holant.Pauli.Sites.Selection

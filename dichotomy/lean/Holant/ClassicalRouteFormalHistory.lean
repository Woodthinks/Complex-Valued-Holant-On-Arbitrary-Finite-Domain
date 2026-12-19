import Holant.ClassicalRoutePrefix
import Holant.ClassicalRouteLocalDeterminacy

/-! Pure histories from one sector have the same successive formal
positions even when their local tuples and intermediate sectors differ.
The common physical schedule records both readings at each prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

abbrev Labels (x : W.Formal) := (W.item x.1).J
abbrev localPosition (x : W.Formal) : W.Positions x.1.1 := ⟨x.1.2,x.2⟩

structure VisitChoice (W : N.Selection) (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ)
    (x : W.Formal) (a : Labels x) where
  row : W.LabelsAt x.1.1
  reads : row x.1.2 = a
  scale : ℂ
  ready : Change.Ready (scale • W.ketAt f x.1.1 row)
  partner : W.Positions x.1.1
  bond : ready.Bond (localPosition x) partner

namespace VisitChoice

variable {x y z : W.Formal} {a : Labels x} {b : Labels y} {c : Labels z}
  (H : Pauli.Physical S) (hf : W.Flat f)

abbrev finish (x : W.Formal) (j : W.Positions x.1.1) (he : ∀ p, N.e p = Equiv.refl D) :=
  W.oppositeFormal he ⟨⟨x.1.1,j.1⟩,j.2⟩

abbrev output (l : VisitChoice W f x a) (he : ∀ p, N.e p = Equiv.refl D) :
    Labels (finish x l.partner he) :=
  (W.wireIndex he ⟨x.1.1,l.partner.1⟩).label (l.row l.partner.1)

def letter (x : W.Formal) (j : W.Positions x.1.1) (hn : localPosition x ≠ j) :
    Schedule W he x (finish x j he) :=
  .visit x.1.1 (localPosition x) j hn

def Reading (s : Schedule W he x y) (a : Labels x) (b : Labels y) : Prop :=
  ∃ M A, (s.rows H hf).relation a b A ∧ Step (W.edgeSectors x a) (W.edgeSectors y b) M A True

theorem Reading.append {s : Schedule W he x y} {t : Schedule W he y z}
    (h : Reading H hf s a b) (k : Reading H hf t b c) :
    Reading H hf (s.append t) a c := by
  obtain ⟨M,A,hA,p⟩ := h
  obtain ⟨N',B,hB,q⟩ := k
  refine ⟨M*N',A*B,(OpenRows.append_relation _ _ H (W.edgeSectors_sectors y)).mpr
    ⟨b,A,B,hA,hB,rfl⟩,?_⟩
  simpa only [and_self] using p.comp q

theorem reads_letter (l : VisitChoice W f x a) {j : W.Positions x.1.1}
    (e : l.partner = j) (hn : localPosition x ≠ j) :
    Reading H hf (letter (he := he) x j hn) a
      (cast (congrArg (fun p => Labels (finish x p he)) e) (l.output he)) := by
  subst j
  obtain ⟨M,hM⟩ := visitRows_step H hf he x.1.1 (localPosition x) l.partner hn l.row l.ready
  have h : l.ready.Bond (localPosition x) l.partner := l.bond
  rw [propext (iff_true_intro h)] at hM
  refine ⟨M,_,⟨l.row,l.reads,rfl,rfl,map_live hM⟩,?_⟩
  have eq : W.firstSpace x.1.1 (localPosition x) l.row = W.edgeSectors x a :=
    congrArg (W.edgeSectors x) l.reads
  exact eq ▸ hM

include H hf in
theorem same_partner (l r : VisitChoice W f x a) : l.partner = r.partner :=
  bond_formal_partner H hf l.ready r.ready (l.reads.trans r.reads.symm) l.bond r.bond

theorem same_after_prefix {o : W.Formal} {d : Labels o} {b' : Labels x}
    (s : Schedule W he o x) (hk : 1 < (W.edgeSectors o d).rank)
    (l : VisitChoice W f x a) (r : VisitChoice W f x b')
    (h : Reading H hf s d a) (k : Reading H hf s d b') : l.partner = r.partner := by
  obtain ⟨M,A,hA,p⟩ := h
  obtain ⟨N',B,hB,q⟩ := k
  rw [← l.reads] at hA p
  rw [← r.reads] at hB q
  exact (bond_after_prefix H hf he s l.ready r.ready l.bond hk p q hA hB).unique r.bond

end VisitChoice

open VisitChoice

inductive FormalHistory (W : N.Selection) (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ)
    (he : ∀ p, N.e p = Equiv.refl D) (x : W.Formal) (a : Labels x) :
    ∀ y : W.Formal, Labels y → ℕ → Type where
  | start : FormalHistory W f he x a x a 0
  | next {y : W.Formal} {b : Labels y} {n : ℕ}
      (s : FormalHistory W f he x a y b n) (l : VisitChoice W f y b) :
      FormalHistory W f he x a (finish y l.partner he) (l.output he) (n+1)

namespace FormalHistory

variable (H : Pauli.Physical S) (hf : W.Flat f)
  {x y z : W.Formal} {a : Labels x} {b : Labels y} {c : Labels z}

private theorem read_partner {o : W.Formal} {u u' : Labels o}
    (l : VisitChoice W f o u) (r : VisitChoice W f o u') (e : r.partner = l.partner) :
    let h := congrArg (fun j => finish o j he) e
    Reading H hf (letter (he := he) o l.partner l.bond.2.1.symm) u (l.output he) ∧
      Reading H hf (letter (he := he) o l.partner l.bond.2.1.symm) u'
        (cast (congrArg Labels h) (r.output he)) := by
  refine ⟨reads_letter H hf l rfl _,?_⟩
  have h := reads_letter (he := he) H hf r e l.bond.2.1.symm
  have hcast : ∀ p (e : r.partner = p),
      cast (congrArg Labels (congrArg (fun j => finish o j he) e)) (r.output he) =
      cast (congrArg (fun j => Labels (finish o j he)) e) (r.output he) := by
    intro p h
    subst p
    rfl
  change Reading H hf _ _ (cast (congrArg Labels (congrArg (fun j => finish o j he) e)) _)
  rw [hcast l.partner e]
  exact h

theorem aligned {n : ℕ} (hk : 1 < (W.edgeSectors x a).rank)
    (s : FormalHistory W f he x a y b n) (t : FormalHistory W f he x a z c n) :
    ∃ e : z = y,
      (n = 0 ∧ cast (congrArg Labels e) c = b) ∨
        ∃ p : Schedule W he x y, Reading H hf p a b ∧
          Reading H hf p a (cast (congrArg Labels e) c) := by
  induction n generalizing y z with
  | zero =>
    cases s
    cases t
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  | succ n ih =>
    cases s with
    | next s l =>
      cases t with
      | next t r =>
        obtain ⟨e,h⟩ := ih s t
        subst e
        rcases h with ⟨h0,_⟩|⟨p,hp,hq⟩
        · subst n
          cases s
          cases t
          have e := same_partner H hf r l
          exact ⟨congrArg (fun j => finish _ j he) e,
            .inr ⟨_,read_partner (he := he) H hf l r e⟩⟩
        · simp only [cast_eq] at hq
          have e := same_after_prefix H hf p hk r l hq hp
          obtain ⟨k,k'⟩ := read_partner (he := he) H hf l r e
          exact ⟨congrArg (fun j => finish _ j he) e,
            .inr ⟨p.append _,Reading.append H hf hp k,Reading.append H hf hq k'⟩⟩

end FormalHistory

variable {x y z : W.Point}

omit [DecidableEq D] in
theorem Leap.formal_choice {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (h : W.Leap f x y M) :
    ∃ l : VisitChoice W f (formalAt x) (sectorAt x),
      finish (formalAt x) l.partner he = formalAt y ∧
        HEq (l.output he) (sectorAt y) := by
  cases h with
  | pair v a c hr i j hb Q u =>
    have eq := u.indices he
    subst y
    exact ⟨⟨a,rfl,c,hr,j,hb⟩,rfl,HEq.rfl⟩

inductive CountedTravel (W : N.Selection) (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ) :
    ∀ x y : W.Point, Matrix (SpaceAt x) (SpaceAt y) ℂ → ℕ → Prop where
  | start (x : W.Point) : CountedTravel W f x x 1 0
  | next {x y z : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
      {T : Matrix (SpaceAt y) (SpaceAt z) ℂ} {n : ℕ}
      (s : CountedTravel W f x y M n) (t : W.Leap f y z T) :
      CountedTravel W f x z (M*T) (n+1)

namespace CountedTravel

variable {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} {n : ℕ}

omit [DecidableEq D] in
theorem history (s : CountedTravel W f x y M n) :
    Nonempty (FormalHistory W f he (formalAt x) (sectorAt x) (formalAt y) (sectorAt y) n) := by
  induction s with
  | start => exact ⟨.start⟩
  | next _ t ih =>
    obtain ⟨l,e,h⟩ := t.formal_choice (he := he)
    obtain ⟨p⟩ := ih
    have hh : cast (congrArg Labels e) (l.output he) = _ := eq_of_heq (cast_heq _ _ |>.trans h)
    exact ⟨formal_next_transport e hh p⟩
where
  formal_next_transport {o u g : W.Formal} {a : Labels o} {b : Labels u} {c : Labels g}
      {n : ℕ} {l : VisitChoice W f u b}
      (e : finish u l.partner he = g) (h : cast (congrArg Labels e) (l.output he) = c)
      (p : FormalHistory W f he o a u b n) :
      FormalHistory W f he o a g c (n+1) := by
    subst g
    cases h
    exact .next p l

include he in
theorem same_formal (H : Pauli.Physical S) (hf : W.Flat f)
    (hs : 1 < (W.pointSpace x).rank)
    (s : CountedTravel W f x y M n) {T : Matrix (SpaceAt x) (SpaceAt z) ℂ}
    (t : CountedTravel W f x z T n) : formalAt y = formalAt z := by
  obtain ⟨s'⟩ := s.history (he := he)
  obtain ⟨t'⟩ := t.history (he := he)
  have h : 1 < (W.edgeSectors (formalAt x) (sectorAt x)).rank := hs
  obtain ⟨eq,_⟩ := FormalHistory.aligned (he := he) H hf h s' t'
  exact eq.symm

end CountedTravel

end Holant.Pauli.Sites.Selection

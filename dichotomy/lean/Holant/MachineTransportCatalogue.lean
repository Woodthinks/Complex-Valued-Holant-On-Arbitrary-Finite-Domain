import Holant.MachineTransportPieces
import Holant.ResiduePieceBounds

/-! The trace projector determines a finite search over the possible
block sizes. The successful shape and the matrix units are available
to the same machine that computed the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Chart.Pieces
open scoped Classical

abbrev Shape (d : ℕ) := Σ n : Fin (d^2+1), Fin n.val → Fin (d^2+1) × Fin (d+1)

namespace Shape
variable {d : ℕ}
abbrev Block (s : Shape d) := Fin s.1.val
abbrev Axis (s : Shape d) (i : s.Block) := Fin (s.2 i).1.val
abbrev multiplicity (s : Shape d) (i : s.Block) := (s.2 i).2.val

instance : Nonempty (Shape d) :=
  ⟨⟨⟨0,Nat.zero_lt_succ _⟩,fun i => Fin.elim0 i⟩⟩
end Shape

variable {A k : Type} [Fintype A] [DecidableEq A] [Field k]

theorem realized_shape {d n : ℕ} {b : Fin n → ℕ}
    {U : ∀ i, Fin (b i) → Fin (b i) → Matrix A A k} {m : Fin n → ℕ}
    (h : Pieces U m) (hn : ∀ i, NeZero (b i)) (hb : Fintype.card A ≤ d) :
    ∃ (s : Shape d) (V : ∀ i, s.Axis i → s.Axis i → Matrix A A k),
      Pieces V s.multiplicity ∧ normalized V s.multiplicity = normalized U m := by
  let _ (i : Fin n) : Nonempty (Fin (b i)) := ⟨⟨0,Nat.pos_of_ne_zero (hn i).out⟩⟩
  obtain ⟨h_n,h_b⟩ := h.factor_bounds
  obtain ⟨r,hr,hU,hQ⟩ := h.bounded_multiplicity
  have hd : Fintype.card A ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hb _
  have hn' : n ≤ d^2 := (by simpa only [Fintype.card_fin] using h_n.trans hd)
  have hb' (i : Fin n) : b i ≤ d^2 := by simpa only [Fintype.card_fin] using (h_b i).trans hd
  let s : Shape d := ⟨⟨n,Nat.lt_succ_of_le hn'⟩,
    fun i => (⟨b i,Nat.lt_succ_of_le (hb' i)⟩,⟨r i,Nat.lt_succ_of_le ((hr i).trans hb)⟩)⟩
  exact ⟨s,U,hU,hQ⟩

variable {X : Type} {K : X → Type} [∀ x, Field (K x)] {enc : X → Word}
  {e : Index K} {d : ℕ} {Q : ∀ x, Matrix (A × A) (A × A) (K x)}

omit [DecidableEq A] in
theorem find_shape (ops : e.RingOps false (fun _ => True) enc) (hQ : MatRead enc e Q)
    (h : ∀ x, ∃ (s : Shape d) (U : ∀ i, s.Axis i → s.Axis i → Matrix A A (K x)),
      Pieces U s.multiplicity ∧ normalized U s.multiplicity = Q x) :
    ∃ (s : X → Shape d)
      (U : ∀ j : Shape d, ∀ x : {x // s x = j}, ∀ i, j.Axis i → j.Axis i → Matrix A A (K x.val)),
      Tests enc s ∧ ∀ j,
        (∀ i a b, MatRead (fun x : {x // s x = j} => enc x.val) (e.pull Subtype.val)
          (fun x => U j x i a b)) ∧
        ∀ x : {x // s x = j}, Pieces (U j x) j.multiplicity ∧ normalized (U j x) j.multiplicity = Q x.val := by
  let p (x : X) (j : Shape d) := ∃ U : ∀ i, j.Axis i → j.Axis i → Matrix A A (K x),
    Pieces U j.multiplicity ∧ normalized U j.multiplicity = Q x
  obtain ⟨s,hs,ok⟩ := Known.witness p (fun j => feasible ops j.multiplicity hQ) h
  have each (j : Shape d) := find (ops.read (fun x : {x // s x = j} => x.val) (.identity _))
    j.multiplicity (hQ.read _ (.identity _)) (fun x => x.property ▸ ok x.val)
  choose U hU good using each
  exact ⟨s,U,hs,fun j => ⟨hU j,good j⟩⟩

omit [DecidableEq A] in
structure Located (enc : X → Word) (e : Index K)
    (Q : ∀ x, Matrix (A × A) (A × A) (K x)) (d : ℕ) where
  shape : X → Shape d
  read_shape : Tests enc shape
  table : ∀ j : Shape d, ∀ x : {x // shape x = j}, ∀ i, j.Axis i → j.Axis i → Matrix A A (K x.val)
  read_table : ∀ j i a b, MatRead (fun x : {x // shape x = j} => enc x.val) (e.pull Subtype.val)
    (fun x => table j x i a b)
  ready : ∀ j (x : {x // shape x = j}),
    Pieces (table j x) j.multiplicity ∧ normalized (table j x) j.multiplicity = Q x.val

end Holant.Oracle.Chart.Pieces

namespace Holant.Oracle.Chart.Transfer
open Pieces

variable {X A B C : Type} {K L : X → Type}
  [∀ x, Field (K x)] [∀ x, Fintype (K x)] [∀ x, Field (L x)] [∀ x, Fintype (L x)]
  [∀ x, Algebra (K x) (L x)] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  {enc : X → Word} {e : Index K} {f : Index L}
  {F : ∀ x, Matrix (A × B) C (K x)} {G : ∀ x, Matrix C (A × B) (K x)}
  {T : ∀ x, Matrix A A (K x)} {Q : ∀ x, Matrix (A × A) (A × A) (K x)} {d : ℕ}

theorem Record.search_pieces (h : ∀ x, Record (F x) (G x) (T x) 1 (Q x))
    (g : Extension.Indexed enc e f) (hQ : MatRead enc e Q) (hd : Fintype.card A ≤ d)
    (hdeg : ∀ x, (d^2).factorial ∣ Module.finrank (K x) (L x))
    (hchar : ∀ x n, 0 < n → n ≤ Fintype.card A → (n : L x) ≠ 0) :
    Nonempty (Located enc f (fun x => (Q x).map (algebraMap (K x) (L x))) d) := by
  have hQ' : MatRead enc f (fun x => (Q x).map (algebraMap (K x) (L x))) :=
    fun a b => g.embed id _ (.identity _) (hQ a b)
  have hg (x : X) : ∃ (s : Shape d) (U : ∀ i, s.Axis i → s.Axis i → Matrix A A (L x)),
      Pieces U s.multiplicity ∧ Pieces.normalized U s.multiplicity = (Q x).map (algebraMap (K x) (L x)) := by
    obtain ⟨n,s,U,m,hN,hU,_,hEq⟩ := (h x).trace_pieces_in_extension
      (Nat.pow_le_pow_left hd _) (hdeg x) (hchar x)
    obtain ⟨r,V,hV,hSame⟩ := realized_shape hU hN hd
    exact ⟨r,V,hV,hSame.trans hEq⟩
  obtain ⟨s,U,hs,hu⟩ := find_shape g.field hQ' hg
  exact ⟨⟨s,hs,U,fun j => (hu j).1,fun j => (hu j).2⟩⟩

end Holant.Oracle.Chart.Transfer

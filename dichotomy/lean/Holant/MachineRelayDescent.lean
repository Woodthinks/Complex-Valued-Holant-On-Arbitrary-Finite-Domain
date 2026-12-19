import Holant.MachineRelay
import Holant.MachineRelayLift

/-!
# Descent of entire packets along typed paths

The integral form is over a common ring. Reduction may land in an
algebraic closure. A computable subfield suffices for the initial
labels and the transition matrices. Every reached line then admits
a lift and has a representative over that same subfield.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Oracle.Chart.Relay
open Matrix Propagation

abbrev Label (D k : Type) := Matrix (D × D) (D × D) k

structure Graph (V K : Type) (A : V → Type) where
  seed : V → Prop
  step : V → V → Prop
  channels : ∀ i j, Matrix (A i) (A j) K → Matrix (A j) (A i) K → Prop
  pairs : ∀ i j, step i j ↔ ∃ W Z, channels i j W Z

variable {V K R Ω E : Type} [Fintype V] [Field K] [CommRing R] [Field Ω]
    {A : V → Type} [∀ v, Fintype (A v)] {g : Graph V K A}
    {u : R →+* ℂ} {ρ : R →+* Ω} {θ : K →+* Ω}
    {P : ∀ i, Label (A i) ℂ → Prop}

def Source (u : R →+* ℂ) (ρ : R →+* Ω) (θ : K →+* Ω)
    {D : Type} (L : Label D ℂ) (M : Label D K) :=
  ∃ T : Label D R, T.map u = L ∧ T.map ρ = M.map θ

structure Descent (g : Graph V K A) (u : R →+* ℂ) (ρ : R →+* Ω) (θ : K →+* Ω)
    (P : ∀ i, Label (A i) ℂ → Prop) : Prop where
  inj : Function.Injective u
  start : ∀ i, g.seed i → ∀ L, P i L → ∃ M, Source u ρ θ L M
  lift : ∀ i j, closure g.seed g.step i → ∀ W Z, g.channels i j W Z →
    ∃ (W' : Matrix (A i) (A j) R) (Z' : Matrix (A j) (A i) R),
      W'.map ρ = W.map θ ∧ Z'.map ρ = Z.map θ ∧
      ∀ N, P j N ↔ ∃ M, P i M ∧ N = pass (W'.map u) (Z'.map u) M

variable (h : Descent g u ρ θ P)
include h

theorem Descent.map {i j : V} (hi : closure g.seed g.step i) {W Z}
    (e : g.channels i j W Z) :
    ∃ f : Label (A i) ℂ → Label (A j) ℂ,
      (∀ N, P j N ↔ ∃ M, P i M ∧ N = f M) ∧
      ∀ L M, Source u ρ θ L M → Source u ρ θ (f L) (pass W Z M) := by
  obtain ⟨W',Z',hw,hz,hf⟩ := h.lift i j hi _ _ e
  refine ⟨pass (W'.map u) (Z'.map u),hf,?_⟩
  rintro L M ⟨T,ht,hm⟩
  exact ⟨pass W' Z' T,by rw [mapped,ht],by rw [mapped,mapped,hw,hz,hm]⟩

theorem Descent.all (i : V) (hi : closure g.seed g.step i) :
    ∀ L, P i L → ∃ M, Source u ρ θ L M := by
  suffices t : closure g.seed g.step i ∧ ∀ L, P i L → ∃ M, Source u ρ θ L M from t.2
  refine (universal g.seed g.step i).mp hi
    (fun j => closure g.seed g.step j ∧ ∀ L, P j L → ∃ M, Source u ρ θ L M) ⟨?_,?_⟩
  · exact fun j hj => ⟨(closed g.seed g.step).1 j hj,h.start j hj⟩
  rintro j k ⟨hj,ih⟩ e
  obtain ⟨W,Z,he⟩ := (g.pairs j k).mp e
  obtain ⟨f,hf,hg⟩ := h.map hj he
  refine ⟨(closed g.seed g.step).2 _ _ hj e,?_⟩
  intro L hl
  obtain ⟨N,hn,rfl⟩ := (hf L).mp hl
  obtain ⟨M,hm⟩ := ih N hn
  exact ⟨pass W Z M,hg _ _ hm⟩

theorem Descent.unique {i : V} {L : Label (A i) ℂ} {M N : Label (A i) K}
    (hm : Source u ρ θ L M) (hn : Source u ρ θ L N) : M = N := by
  obtain ⟨T,ht,he⟩ := hm
  obtain ⟨B,hb,hz⟩ := hn
  have eq : T = B := Matrix.ext fun a b => h.inj (congrFun (congrFun (ht.trans hb.symm) a) b)
  subst B
  exact Matrix.ext fun a b => θ.injective (congrFun (congrFun (he.symm.trans hz) a) b)

omit h
variable (encode : ∀ i, Label (A i) K ↪ E)

def good (u : R →+* ℂ) (ρ : R →+* Ω) (θ : K →+* Ω)
    (P : ∀ i, Label (A i) ℂ → Prop) (i : V) (x : E) :=
  ∃ L M, P i L ∧ Source u ρ θ L M ∧ encode i M = x

def Graph.move (g : Graph V K A) (a b : V × E) :=
  ∃ W Z M, g.channels a.1 b.1 W Z ∧ encode a.1 M = a.2 ∧ encode b.1 (pass W Z M) = b.2

include h in
theorem Descent.packet {initial : V × E → Prop}
    (hs : ∀ i x, initial (i,x) ↔ g.seed i ∧ good encode u ρ θ P i x) :
    Lift g.seed g.step initial (g.move encode) (good encode u ρ θ P) := by
  refine ⟨hs,?_,?_⟩
  · rintro i j a b hi ⟨L,M,hL,hM,rfl⟩ ⟨W,Z,N,hc,he,hb⟩
    obtain ⟨f,hf,hg⟩ := h.map hi hc
    have : N = M := (encode i).injective he
    subst N
    exact ⟨(g.pairs i j).mpr ⟨W,Z,hc⟩,f L,pass W Z M,
      (hf _).mpr ⟨L,hL,rfl⟩,hg L M hM,hb⟩
  rintro i j hi e b ⟨L,M,hL,hM,rfl⟩
  obtain ⟨W,Z,hc⟩ := (g.pairs i j).mp e
  obtain ⟨f,hf,hg⟩ := h.map hi hc
  obtain ⟨B,hB,rfl⟩ := (hf L).mp hL
  obtain ⟨N,hN⟩ := h.all i hi B hB
  have he := h.unique (i := j) (hg B N hN) hM
  exact ⟨encode i N,⟨B,N,hB,hN,rfl⟩,W,Z,N,hc,rfl,congrArg (encode j) he⟩

end Holant.Oracle.Chart.Relay

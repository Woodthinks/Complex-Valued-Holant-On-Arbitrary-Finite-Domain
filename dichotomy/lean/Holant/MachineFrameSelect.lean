import Holant.MachineFrame
import Holant.MachineChartSearch

/-!
# Extracting a full factor chart

The machine takes a projection and a bounded family of slices. A
geometric witness certifies that finite search succeeds. Only the
chosen chart and the entries of the compressed slices are exposed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Frame
variable {A B D T k r : Type} [Fintype A] [Fintype B] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [CommRing k] [CommRing r]

def change (ι : k →+* r) (P : Matrix D D k) (F : T → Matrix D D k) :
    Given D T → r := data (P.map ι) (fun t => (F t).map ι)

omit [Fintype D] in
theorem changed (ι : k →+* r) (P : Matrix D D k) (F : T → Matrix D D k) :
    ι ∘ data P F = change ι P F := by
  funext j
  rcases j with ⟨_|t,i,j⟩ <;> rfl

theorem lift (ι : k →+* r) {P : Matrix D D k} {F : T → Matrix D D k}
    {U : Matrix D (A × B) k} {V : Matrix (A × B) D k} {W : T → Matrix A A k}
    (h : Frame P F U V W) :
    Frame (P.map ι) (fun t => (F t).map ι) (U.map ι) (V.map ι) (fun t => (W t).map ι) := by
  have g := (equations A B D T).change ι (witness h)
  rw [changed] at g
  exact (realizes (v := ι ∘ pack U V W)).mp g

variable {X : Type} {K L Ω : X → Type} {enc : X → Word}
variable [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Algebra (K x) (L x)] [∀ x, Fintype (L x)]
variable [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
variable {e : Index K} {f : Index L} {n : ℕ} [Fintype T]

theorem select (d : (equations A B D T).Sufficient K Ω n) (g : Extension.Indexed enc e f)
    (hd : ∀ x, n ∣ Module.finrank (K x) (L x))
    {P : ∀ x, Matrix D D (K x)} {F : ∀ x, T → Matrix D D (K x)}
    (hp : ∀ i j, e.Item false (fun _ => True) enc (fun x => P x i j))
    (hf : ∀ t i j, e.Item false (fun _ => True) enc (fun x => F x t i j))
    (h : ∀ x, ∃ (U : Matrix D (A × B) (Ω x)) (V : Matrix (A × B) D (Ω x))
      (W : T → Matrix A A (Ω x)), Frame ((P x).map (algebraMap (K x) (Ω x)))
        (fun t => (F x t).map (algebraMap (K x) (Ω x))) U V W) :
    ∃ (U : ∀ x, Matrix D (A × B) (L x)) (V : ∀ x, Matrix (A × B) D (L x))
        (W : ∀ x, T → Matrix A A (L x)),
      (∀ i j, f.Item false (fun _ => True) enc (fun x => U x i j)) ∧
      (∀ i j, f.Item false (fun _ => True) enc (fun x => V x i j)) ∧
      (∀ t i j, f.Item false (fun _ => True) enc (fun x => W x t i j)) ∧
      ∀ x, Frame ((P x).map (algebraMap (K x) (L x)))
        (fun t => (F x t).map (algebraMap (K x) (L x))) (U x) (V x) (W x) := by
  let c := fun x => data (P x) (F x)
  have hc : Read enc e c := by
    rintro ⟨_|t,i,j⟩
    · exact hp i j
    · exact hf t i j
  have hw (x : X) : ∃ v : Entry A B D T → Ω x,
      (equations A B D T).Holds (algebraMap (K x) (Ω x) ∘ c x) v := by
    obtain ⟨U,V,W,hx⟩ := h x
    rw [show c x = data (P x) (F x) from rfl,changed]
    exact ⟨pack U V W,witness hx⟩
  obtain ⟨v,hv,r⟩ := d.select g hd hc hw
  refine ⟨fun x => left (v x),fun x => right (v x),fun x => part (v x),
    fun i j => hv (.inl (i,j)),fun i j => hv (.inr (.inl (i,j))),
    fun t i j => hv (.inr (.inr (t,i,j))),fun x => ?_⟩
  have hx := r x
  rw [show c x = data (P x) (F x) from rfl,changed] at hx
  exact realizes.mp hx

end Holant.Oracle.Chart.Frame

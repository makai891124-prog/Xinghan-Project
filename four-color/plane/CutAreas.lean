import EdgeInclusion

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}

def black : Hue := (false,false)
def white : Hue := (false,true)

lemma two_tones : white ≠ black := by decide

def dry (K : Finset V) (H : Finset (V × V)) := ∀ e ∈ H, e.1 ∉ K ∧ e.2 ∉ K

def closedArea (K : Finset V) (b : V) (H : Finset (V × V)) (P : V → Prop) :=
  ¬ P b ∧ (∀ i, P i → i ∉ K) ∧ (∀ e ∈ H, P e.1 ↔ P e.2)

def spansFrom (K : Finset V) (b : V) (H : Finset (V × V)) :=
  ∀ P, closedArea K b H P → ∀ i, ¬ P i

def staged (K : Finset V) (b : V) (f : V → Hue) :=
  f b = white ∧ ∀ j, f j = black ↔ j ∈ K

def baseTone (K : Finset V) (i : V) := if i ∈ K then black else white

lemma spans_unique (h : spansFrom K b H) (m : staged K b f) (p : joined H f) :
    f = baseTone K := by
  let T := fun i => i ∉ K ∧ f i ≠ white
  have q : closedArea K b H T := by
    refine ⟨fun t => t.2 m.1,fun _ t => t.1,?_⟩
    intro e he
    have eq := p _ he
    unfold T
    rw [←m.2,←m.2,eq]
  funext j
  by_cases a : j ∈ K
  · rw [baseTone,ite_eq_left a]
    exact (m.2 _).mpr a
  · rw [baseTone,ite_eq_right a]
    by_contra ne
    exact h T q j ⟨a,ne⟩

variable [Fintype V]

def shadesAt (K : Finset V) (b : V) : Tables V := Finset.univ.filter (staged K b)

theorem connected_count (h : spansFrom K b H) (n : b ∉ K) (d : dry K H) :
    ((shadesAt K b).filter (joined H)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨baseTone K,?_⟩
  ext f
  simp only [shadesAt,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  refine ⟨fun t => spans_unique h t.1 t.2,?_⟩
  rintro rfl
  refine ⟨⟨ite_eq_right n,?_⟩,?_⟩
  · intro j
    by_cases a : j ∈ K <;> simp [baseTone,a,two_tones]
  · intro e he
    rw [baseTone,baseTone,ite_eq_right (d _ he).1,ite_eq_right (d _ he).2]

end Xinghan.Plane

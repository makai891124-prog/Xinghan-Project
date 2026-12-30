import RimProbeSlice

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


def ten {α : Type} (a b c d e f g h i j : α) : Fin 10 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | 8 => i
  | 9 => j

lemma ten_ext {α : Type} {v w : Fin 10 → α}
    (a : v 0 = w 0) (b : v 1 = w 1) (c : v 2 = w 2) (d : v 3 = w 3) (e : v 4 = w 4)
    (f : v 5 = w 5) (g : v 6 = w 6) (h : v 7 = w 7) (i : v 8 = w 8) (j : v 9 = w 9) : v = w := by
  funext i₀
  match i₀ with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | 5 => exact f
  | 6 => exact g
  | 7 => exact h
  | 8 => exact i
  | 9 => exact j

abbrev Deca := Fin 10 → Hue

/-- One neighbour of the five-valent centre. -/
def wedge (m a b c x : Hue) := x ≠ m ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c

def Crown (t : Deca) (m a b c d e : Hue) : Prop :=
  wedge m (t 0) (t 1) (t 2) a ∧ wedge m (t 2) (t 3) (t 4) b ∧
  wedge m (t 4) (t 5) (t 6) c ∧ wedge m (t 6) (t 7) (t 8) d ∧
  wedge m (t 8) (t 9) (t 0) e ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ a

def FillTen (t : Deca) : Prop := ∃ m a b c d e, Crown t m a b c d e

def turnTwo (i : Fin 10) : Fin 10 := ⟨(i.val + 2) % 10, by omega⟩
def reverseTen (i : Fin 10) : Fin 10 := ⟨(10-i.val) % 10, by omega⟩

lemma right_wedge {a b c d x : Hue} (h : wedge a b c d x) : wedge a d c b x :=
  ⟨h.1,h.2.2.2,h.2.2.1,h.2.1⟩

lemma fill_turn {t : Deca} (k : FillTen (t ∘ turnTwo)) : FillTen t := by
  obtain ⟨m,a,b,c,d,e,v,w,x,y,z,i,j,l,o,p⟩ := k
  exact ⟨m,e,a,b,c,d,z,v,w,x,y,p,i,j,l,o⟩

lemma fill_reverse {t : Deca} (k : FillTen (t ∘ reverseTen)) : FillTen t := by
  obtain ⟨m,a,b,c,d,e,v,w,x,y,z,i,j,l,o,p⟩ := k
  exact ⟨m,e,d,c,b,a,right_wedge z,right_wedge y,right_wedge x,right_wedge w,
    right_wedge v,o.symm,l.symm,j.symm,i.symm,p.symm⟩

structure ClosedTen (E : Finset (V × V)) (u : Fin 10 → V) (T : Tables V) : Prop where
  disk : diskOrderOn E u
  flex : Flexible E T
  ren : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T
  no : ∀ f ∈ T, ¬ FillTen (f ∘ u)

def Stalled (t : Deca) : Prop :=
  ∃ (V : Type) (E : Finset (V × V)) (u : Fin 10 → V) (T : Tables V),
    ClosedTen E u T ∧ ∃ f ∈ T, f ∘ u = t

end Frontier

end Xinghan.Plane

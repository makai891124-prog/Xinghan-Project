import ThirteenSmallControlFourth

/-! 有向边出现的位置唯一，允许同一条实边反向再用一次。 -/

namespace Xinghan.Joint.SmallControl

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}


variable {t r : Face V} {s₀ : List (Face V)}

theorem from_side (h : (x,y) ∈ sides t) : ∃ a, swings t a x y := by
  obtain ⟨a,b,c⟩ := t
  simp only [sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · exact ⟨c,.inr (.inl rfl)⟩
  · exact ⟨a,.inl rfl⟩
  · exact ⟨b,.inr (.inr rfl)⟩
  contradiction

theorem from_turn (h : swings t a x y) : (x,y) ∈ Stream.around a t := by
  rcases h with rfl|rfl|rfl <;> simp [Stream.around,mem_trace]

theorem no_repeat (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (sub : s₀ ⊆ fs) (nd : ∀ i, (linkTable s₀ i).Nodup) :
    (s₀.flatMap sides).Nodup := by
  induction s₀ with
  | nil => exact List.nodup_nil
  | cons t s ih =>
    have q := sub List.mem_cons_self
    obtain ⟨a,b,c⟩ := t
    have real := m.1.1 _ q
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨?_,ih (fun _ u => sub (List.mem_cons_of_mem _ u)) (fun i => ?_),?_⟩
    · have ab : a ≠ b := by rintro rfl; exact (cut G v).irr _ real.1
      have bc : b ≠ c := by rintro rfl; exact (cut G v).irr _ real.2.1
      have ca : c ≠ a := by rintro rfl; exact (cut G v).irr _ real.2.2
      simp [sides,ab,bc,ca.symm]
    · have p := nd i
      rw [table_cons] at p
      exact (List.nodup_append.mp p).2.1
    rintro ⟨x,y⟩ h _ l rfl
    obtain ⟨r,u,k⟩ := List.mem_flatMap.mp l
    obtain ⟨i,f⟩ := from_side h
    obtain ⟨j,g⟩ := from_side k
    have e := one_third w m (f.face q) (g.face (sub (List.mem_cons_of_mem _ u)))
    subst j
    have p := nd i
    rw [table_cons] at p
    exact (List.nodup_append.mp p).2.2 _ (from_turn f) _ (mem_table.mpr (g.face u)) rfl

theorem sides_once (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs) :
    (fs.flatMap sides).Nodup :=
  no_repeat w m (List.Subset.refl _) (link_nodup w m)

end Xinghan.Joint.SmallControl

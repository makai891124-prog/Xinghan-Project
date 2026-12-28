import ThirteenRelayRemain

/-! 记录同一对实现的三条性质。原处 D 集相等且 C 集不同，下一处都是单例，两份外来单例能锁定原处的所有剩余实现。 -/

namespace Xinghan.Joint.Relay

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate scene)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}

variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {r₀ : Panel G v Y l tones γ} {D₀ : List (V → Color)}

structure relay (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (δ η : V → Color) : Prop where
  ok : p.legal δ
  fine : p.legal η
  sameD : dye_set δ .D = dye_set η .D
  diffC : dye_set δ .C ≠ dye_set η .C
  together : mask δ = mask η
  forward : singles (next_panel p bad) (step G v Y δ) (step G v Y η)
  rest : remaining p δ η

theorem relay.ne {bad : ¬DoubleUse G v} (h : relay p bad δ η) : δ ≠ η := by
  intro d
  subst η
  exact h.diffC rfl

theorem make_relay (h : Trio p q r₀) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (t : p.onlyBC q r₀ ts) :
    ∃ δ η, relay p bad δ η := by
  have a := t.1.1.1
  have b := t.1.1.2.1
  have big : 2 * p.space.length = (p.space ++ q.space ++ r₀.space).length := by
    simp only [List.length_append]
    omega
  obtain ⟨_,_,_,_,i,j,_,_,_,on,_,out,_⟩ := t
  obtain ⟨δ,η,l₁,l₂,e,d⟩ := choose_two p on out
  have ne : δ ≠ η := by rintro rfl; exact d rfl
  have v : double_at p δ η := ⟨l₁,l₂,ne⟩
  obtain ⟨x,o⟩ := p.space_spec.mp l₁
  obtain ⟨y,k⟩ := p.space_spec.mp l₂
  refine ⟨δ,η,x,y,e,d,o.trans k.symm,?_,v.exact h a⟩
  exact ⟨next_legal p bad x,next_legal p bad y,fun k => ne (step_inj _ _ _ k),
    next_unique p bad (surface_rim m) h.full big l₁,
    next_unique p bad (surface_rim m) h.full big l₂⟩

end Xinghan.Joint.Relay

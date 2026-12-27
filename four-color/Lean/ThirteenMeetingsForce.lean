import ThirteenMeetingsShortcut

/-! 从第二圈移走一个有圈外邻点的公共点。圈上的剩余部分与它的补集都保持相连。 -/

namespace Xinghan.Joint.Meetings

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

def broad (G : Graph V) (s : List V) :=
  ∀ x ∈ s, ∀ a b, ∃ i, G.edge x i ∧ i ≠ a ∧ i ≠ b

theorem extra_neighbor (u : Supports G s) (g : broad G s)
    (h : peripheral G s D) (m : x ∈ nodes D) : ∃ i, G.edge x i ∧ i ∉ nodes D := by
  obtain ⟨a,b,_,_,_,t⟩ := around h m
  obtain ⟨i,e,f,k⟩ := g x (located u h.closed.choose_spec m) a b
  exact ⟨i,e,fun n => (t _ n e).elim f k⟩

theorem punctured (u : Supports G s) (g : broad G s)
    (h : peripheral G s D) (m : x ∈ nodes D) : connectedPart G s (minusOne D x) := by
  refine ⟨fun _ _ => minus_connected h m,?_⟩
  obtain ⟨i,e,k⟩ := extra_neighbor u g h m
  let R := fun j => ¬minusOne D x j
  have a : R i := fun n => k n.1
  have access (j) (t : j ∈ s) (p : R j) : Walk G.edge R i j := by
    by_cases f : j = x
    · subst j
      exact .step (.start a) (.inr e) p
    have l := h.connected _ _ (u.2 _ _ e).2 t k (fun b => p ⟨b,f⟩)
    exact Fixed.stay_inside l fun _ t r => t.ends r.1
  exact fun j y t w l f => (reverse_walk (access j t l)).append (access y w f)

theorem forced (u : Supports G s) (pl : Planar G) (g : broad G s)
    (h : peripheral G s D) (l : peripheral G s E)
    (m : along E x) (p : (x,a) ∈ D) (q : (b,x) ∈ D)
    (n : along E a) (r : along E b) : ∀ i, along D i → along E i := by
  have e := Eliminate.travel_uses h.closed.choose_spec _ _ p
  have f := Eliminate.travel_uses h.closed.choose_spec _ _ q
  have y : common D (minusOne E x) a :=
    ⟨arrived h.closed.choose_spec p,n,by rintro rfl; exact G.irr _ e⟩
  have z : common D (minusOne E x) b :=
    ⟨at_source q,r,by rintro rfl; exact G.irr _ f⟩
  have w := intersection u pl h (punctured u g l m) y z
  intro i t
  by_cases d : i = x
  · exact d.symm ▸ m
  exact (no_shortcut h p q w (fun _ k => ⟨k.1,k.2.2⟩) t d).2.1

end Xinghan.Joint.Meetings

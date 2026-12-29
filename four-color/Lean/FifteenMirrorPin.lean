import FifteenMirrorBuild

/-!
固定全部虚线和每条环的一个起始值，最多剩下一份合法赋值。这样的赋值存在，当且仅当每个代表都被那条环的作用送回自己。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}

theorem march (u : path f i A) (v : path g j A) (w : Agree f g (pins A))
    (s : atFront f i A=atFront g j A) : Agree f g (rim A) := by
  induction A with
  | nil => simp [Agree,rim]
  | cons p A ih =>
    obtain ⟨e,m⟩ := p
    change f e=g e at s
    have t := u.1
    rw [w m List.mem_cons_self,s] at t
    have next := Option.some.inj (t.symm.trans v.1)
    have y := ih u.2 v.2 (fun x hx => w _ (List.mem_cons_of_mem _ hx)) next
    intro x h
    rcases List.mem_cons.mp h with a|a
    · exact a ▸ s
    exact y _ a

theorem dictates (u : Proper (web B) f) (v : Proper (web B) g)
    (w : Agree f g (wires B)) (s : Agree f g (chairs B)) :
    Agree f g (ribs B) := by
  induction B with
  | nil => simp [Agree,ribs]
  | cons A B ih =>
    cases A with
    | nil => exact ih u v w s
    | cons p A =>
      obtain ⟨e,m⟩ := p
      let L := (e,m)::A
      have a : Proper (loop L) f := fun x h => u x (List.mem_append_left _ h)
      have b : Proper (loop L) g := fun x h => v x (List.mem_append_left _ h)
      have head : Agree f g (rim L) :=
        march ((line_at L _ e).mp a) ((line_at L _ e).mp b)
          (fun x h => w _ (List.mem_append_left _ h)) (s _ List.mem_cons_self)
      have tail := ih (fun x h => u x (List.mem_append_right _ h))
        (fun x h => v x (List.mem_append_right _ h))
        (fun x h => w x (List.mem_append_right _ h))
        (fun x h => s x (List.mem_cons_of_mem _ h))
      intro x hx
      change x∈rim L++ribs B at hx
      exact (List.mem_append.mp hx).elim (head x) (tail x)

theorem pinning (B : List (List (E × E))) : Pins (web B) (chairs B++wires B) := by
  intro f g u v w x h
  have a : Agree f g (wires B) := fun x t => w _ (List.mem_append_right _ t)
  have t := dictates u v a (fun x t => w _ (List.mem_append_left _ t))
  exact ((all_edges ..).mp h).elim (t x) (a x)

theorem agrees_accept (a : Agree g f (chairs B)) (u : accept (tickets f B) g) :
    accept (tickets f B) f := by
  intro p t
  have w : p.1 ∈ chairs B := (chairs_eq B f) ▸ List.mem_map.mpr ⟨p,t,rfl⟩
  rw [←a _ w]
  exact u _ t

variable [DecidableEq E]

theorem exact_pins (l : Layout B) : accept (tickets f B) f ↔
    ∃ g, Agree g f (chairs B++wires B) ∧ Proper (web B) g := by
  constructor
  · intro h
    obtain ⟨g,t,b,p⟩ := assemble _ l (requiring.mpr h)
    have a : Agree g f (wires B) := fun x e => t _ (fun y => l.2 _ y e)
    exact ⟨g,fun x e => (List.mem_append.mp e).elim (b _) (a _),p⟩
  rintro ⟨g,a,p⟩
  exact agrees_accept (fun x e => a _ (List.mem_append_left _ e))
    (check_necessary p (fun x e => a _ (List.mem_append_right _ e)))

end Xinghan.Marked.Mirror

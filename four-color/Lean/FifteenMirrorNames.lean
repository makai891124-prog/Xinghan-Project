import FifteenMirrorSeats

/-!
核对实际出现的边名。任何一条实线或虚线都有顶点记录，其他名字不会影响合法性。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}

theorem connected {X Y : List (Star E)} : edges (X++Y)=edges X++edges Y := by
  induction X with
  | nil => rfl
  | cons v X ih => simp [edges,ih]

theorem on_line (A : List (E × E)) (t x : E) :
    (x∈rim A ∨ x∈pins A → x∈edges (line t A)) ∧
    (x∈edges (line t A) → x∈rim A ∨ x∈pins A ∨ x=t) := by
  induction A with
  | nil => simp [line,edges,rim,pins]
  | cons v A ih =>
    obtain ⟨e,m⟩ := v
    have last : x=atFront id t A → x∈rim A ∨ x=t := by
      cases A with
      | nil => exact Or.inr
      | cons _ _ => exact fun h => Or.inl (List.mem_cons.mpr (Or.inl h))
    rw [line,edges]
    change (x∈e::rim A ∨ x∈m::pins A → _) ∧ (_ → x∈e::rim A ∨ x∈m::pins A ∨ x=t)
    simp only [List.mem_cons]
    grind only

theorem on_loop (A : List (E × E)) (x : E) :
    x ∈ edges (loop A) ↔ x∈rim A ∨ x∈pins A := by
  cases A with
  | nil => simp [loop,edges,rim,pins]
  | cons v A =>
    obtain ⟨e,m⟩ := v
    obtain ⟨l,r⟩ := on_line ((e,m)::A) e x
    refine ⟨fun h => ?_,l⟩
    rcases r h with a|a|a
    · exact .inl a
    · exact .inr a
    exact .inl (List.mem_cons.mpr (Or.inl a))

theorem all_edges (B : List (List (E × E))) (x : E) :
    x∈edges (web B) ↔ x∈ribs B ∨ x∈wires B := by
  induction B with
  | nil => simp [web,edges,ribs,wires]
  | cons A B ih =>
    change x∈edges (loop A++web B) ↔ x∈rim A++ribs B ∨ x∈pins A++wires B
    rw [connected,List.mem_append,List.mem_append,List.mem_append,on_loop,ih]
    grind only

theorem layout_cons : Layout (A::B) ↔
    (rim A).Nodup ∧ (ribs B).Nodup ∧ apart (rim A) (ribs B) ∧
      apart (rim A) (pins A++wires B) ∧ apart (ribs B) (pins A++wires B) := by
  change (rim A++ribs B).Nodup ∧ apart (rim A++ribs B) (pins A++wires B) ↔ _
  rw [List.nodup_append]
  simp only [apart,List.mem_append]
  grind only

theorem save (h : Layout (A::B)) : Layout B := by
  obtain ⟨_,b,_,_,a⟩ := layout_cons.mp h
  exact ⟨b,fun x t y => a x t (List.mem_append_right _ y)⟩

variable [DecidableEq E]

theorem reg (B : List (List (E × E))) (x : E) :
    x∈names (web B) ↔ x∈ribs B ∨ x∈wires B :=
  (mem_dedup _ _).trans (all_edges ..)

theorem keep_web (a : Agree f g (ribs B)) (b : Agree f g (wires B))
    (p : Proper (web B) f) : Proper (web B) g := by
  apply proper_agrees (names_cover _) _ p
  intro x t
  exact ((reg ..).mp t).elim (a _) (b _)

end Xinghan.Marked.Mirror

import FifteenCensusRows

/-!
整数计数至少要八轮。把 31 类各自的人数限制到从零至三十二的十六次方减一，比较输入与摘要的可能数。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def form (P : List (List Border)) (X : Crowd) := (rows P).map (left X)

theorem line {α β : Type} {s : List α} {f g : α → β}
    (a : s.map f=s.map g) : ∀ j∈s,f j=g j := by
  induction s with
  | nil => simp
  | cons j s ih =>
    simp only [List.map_cons,List.cons.injEq] at a
    exact List.forall_mem_cons.mpr ⟨a.1,ih a.2⟩

theorem exact_width (p : 0<b) (X : Crowd) (u : ∀ i<31,X i<b) :
    (form P X).length=1+4*P.length ∧ ∀ i∈form P X,i<32*b := by
  refine ⟨by rw [form,List.length_map,row_size],?_⟩
  intro i r
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp r
  exact Nat.lt_of_le_of_lt (cover u) (by omega)

theorem exact_lower (h : Reads 0 P) : 8≤P.length := by
  obtain ⟨R,r,s,u⟩ := shortened P
  let b := 32^16
  have t : Identifies (form R) b := by
    intro X Y _ _ a
    have w : same 0 (rows R) X Y := by
      intro l q
      rw [line (s:=rows R) (f:=left X) (g:=left Y) a l q]
    simpa using h X Y (u _ _ _ (outline s w))
  have k := capacity (b:=b) (k:=1+4*R.length) (a:=32*b) (by decide) _ (exact_width (by decide)) t
  apply Classical.byContradiction
  intro f
  have v := Nat.pow_le_pow_right (by decide : 0<32*b) (show 1+4*R.length≤29 by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans k v) (by decide)

theorem seven_fail (k : P.length≤7) :
    ∃ X Y : Crowd,Agree 0 P X Y ∧ ∃ i<31,X i≠Y i := by
  apply Classical.byContradiction
  intro a
  have h : Reads 0 P := by
    intro X Y u i z
    apply Classical.byContradiction
    intro e
    exact a ⟨X,Y,u,i,z,by simpa using e⟩
  have := exact_lower h
  omega

end Xinghan.Marked.Listen.Hear.Census

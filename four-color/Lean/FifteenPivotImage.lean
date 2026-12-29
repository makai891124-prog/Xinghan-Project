import FifteenPivotBit

/-!
一行决定当前开关后，其余涉及它的行改为与之异或。
新系统与旧系统可以双向还原任意目标，保留全部行的同时可达性。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def flipBy (b : Bool) (t : List Bool) := t.map (fun i => b ^^ i)

theorem flip_len (b : Bool) (t : List Bool) :
    (flipBy b t).length = t.length := List.length_map _

theorem flip_back (b : Bool) (t : List Bool) : flipBy b (flipBy b t) = t := by
  simp [flipBy,List.map_map,Function.comp_def]

theorem image (x : S) (l : List S) (ls gs : List (List S)) (c : S → Bool)
    {b : Bool} (v : bit (x::l) c = b) :
    signal (surround x (l::ls) gs) c =
      b :: (flipBy b (signal (mix l ls) c) ++ signal gs c) := by
  rw [show surround x (l::ls) gs = (x::l)::surround x ls gs from rfl]
  simp only [signal,List.map_cons,v,List.cons.injEq,true_and,surround,List.map_append,mix,
    flipBy,List.map_map,Function.comp_def,List.append_cancel_right_eq]
  have add : ∀ k : List S, bit (x::k) c = (b ^^ bit (cancelSeeds (l++k)) c) := by
    intro k
    rw [bit_cancel,bit_append,← v,bit,bit,Bool.xor_assoc]
    simp
  simp only [add]

theorem reduce_onto (x : S) (l : List S) (ls gs : List (List S))
    (h : Onto (surround x (l::ls) gs)) : Onto (mix l ls ++ gs) := by
  intro w k
  rw [List.length_append] at k
  obtain ⟨a,b,rfl,h₁,h₂⟩ := split_target _ _ w k
  obtain ⟨c,m⟩ := h (false::(a++b)) (by simp [surround,h₁,h₂,mix])
  rw [image x l ls gs c rfl,List.cons.injEq] at m
  obtain ⟨u,v⟩ := m
  rw [u] at v
  refine ⟨c,?_⟩
  rw [signal_append]
  simpa [flipBy] using v

theorem expand_onto (f : x ∉ s) (u : used s (l::ls)) (v : used s gs)
    (h : Onto (mix l ls ++ gs)) : Onto (surround x (l::ls) gs) := by
  intro w k
  cases w with
  | nil => simp [surround] at k
  | cons b w =>
    have z : w.length = ls.length + gs.length := by simpa [surround] using k
    obtain ⟨a,t,rfl,h₁,h₂⟩ := split_target _ _ w z
    obtain ⟨c,r⟩ := h (flipBy b a ++ t) (by simp [flip_len,h₁,h₂,mix])
    obtain ⟨q,p⟩ := signal_split _ _ c (by simp [flip_len,h₁,mix] :
      (flipBy b a).length = (mix l ls).length) r
    let e := b ^^ bit l c
    have b₀ : bit (x::l) (setBit x e c) = b := by
      rw [bit,outside (fun m => f (u _ List.mem_cons_self _ m))]
      simp [setBit,e]
    refine ⟨setBit x e c,?_⟩
    rw [image _ _ _ _ _ b₀,outside_all f v,outside_all f (mix_used u),q,p,flip_back]

end Xinghan.Marked.Pivot

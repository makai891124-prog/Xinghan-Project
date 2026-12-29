import FifteenDiamondChain

/-!
核对同一根线的两头各有一个端口。三族偶度子图覆盖全部边，因而没有桥。
此处直接看关联表，不输入着色。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

def atPort (e : Edge) (i : Nat) := [(i,port)].count e

theorem count_tile (e : Edge) (i j : Nat) :
    (edges (tile i j)).count e = 2*(inside i).count e + atPort e i + atPort e j := by
  simp only [tile,edges,inside,atPort,List.count_cons,List.count_nil]
  omega

theorem roster_step (e : Edge) (i : Nat) :
    (roster (i+1)).count e = (roster i).count e + (inside i).count e + atPort e i := by
  simp only [roster,bulk,ports,List.count_append,List.count_cons,atPort,List.count_nil]
  omega

theorem imbalance (k n : Nat) (e : Edge) :
    (edges (chain k (n+1))).count e + atPort e n =
    2*(roster (n+1)).count e + atPort e k := by
  induction n with
  | zero =>
    rw [chain,edges_append,List.count_append,count_tile,roster_step,prev]
    have h : (edges (chain k 0)).count e = 0 := rfl
    have a : (roster 0).count e = 0 := rfl
    omega
  | succ n ih =>
    rw [chain,edges_append,List.count_append,count_tile,roster_step,prev]
    omega

theorem twice (n : Nat) : (edges (ring n)).Perm (roster (n+1) ++ roster (n+1)) := by
  apply List.perm_iff_count.mpr
  intro e
  have t := imbalance n n e
  rw [ring,List.count_append]
  omega

theorem paired (n : Nat) : Paired (ring n) := ⟨_,roster_nd _,twice n⟩

theorem all_names (n : Nat) : (names (ring n)).Perm (roster (n+1)) := by
  apply (List.perm_ext_iff_of_nodup (names_nodup _) (roster_nd _)).mpr
  intro e
  rw [names,mem_dedup,(twice n).mem_iff,List.mem_append,or_self]

theorem corners {t' : Star Edge} (h : t' ∈ chain k n) :
    ∃ i<n, t' ∈ tile i (prev k i) := by
  induction n with
  | zero => simp [chain] at h
  | succ n ih =>
    rw [chain,List.mem_append] at h
    rcases h with h|h
    · exact ⟨n,Nat.lt_succ_self _,h⟩
    obtain ⟨i,u,v⟩ := ih h
    exact ⟨i,Nat.lt_succ_of_lt u,v⟩

theorem no_loop (n : Nat) : NoLoop (ring n) := by
  intro v h
  obtain ⟨i,_,m⟩ := corners (k := n) (n := n+1) h
  simp [tile] at m
  rcases m with rfl|rfl|rfl|rfl <;> simp

def arc : Side → Bool
  | A | C | port => true
  | _ => false

def first : Side → Bool
  | A | B | .Z => true
  | _ => false

def last : Side → Bool
  | C | D | .Z => true
  | _ => false

theorem cycles (n : Nat) (u : Side → Bool) (m : u=arc ∨ u=first ∨ u=last) :
    EvenAt (ring n) (fun e => u e.2) := by
  intro v h
  obtain ⟨i,_,a⟩ := corners (k := n) (n := n+1) h
  simp [tile] at a
  rcases a with rfl|rfl|rfl|rfl <;> rcases m with rfl|rfl|rfl <;> rfl

theorem bridgeless (n : Nat) : NoBridge (ring n) := by
  rintro ⟨i,a⟩ _
  have h : ∃ u, (u=arc ∨ u=first ∨ u=last) ∧ u a = true := by
    cases a
    · exact ⟨arc,.inl rfl,rfl⟩
    · exact ⟨first,.inr (.inl rfl),rfl⟩
    · exact ⟨arc,.inl rfl,rfl⟩
    · exact ⟨last,.inr (.inr rfl),rfl⟩
    · exact ⟨first,.inr (.inl rfl),rfl⟩
    exact ⟨arc,.inl rfl,rfl⟩
  obtain ⟨u,m,v⟩ := h
  exact ⟨_,cycles n u m,v⟩

end Xinghan.Marked.Diamond

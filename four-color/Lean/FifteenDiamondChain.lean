import FifteenDiamondPort

/-!
从第 n 段到第零段。第 i 段连着自己的端口 i 和前一个端口。零段接回 n。
顶点是三端口，边名是段号和在段内的位置。内部边与相邻段的共用端口各有自己的清单。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

def prev (k : Nat) : Nat → Nat
  | 0 => k
  | i+1 => i

def chain (k : Nat) : Nat → List (Star Edge)
  | 0 => []
  | i+1 => tile i (prev k i) ++ chain k i

/-- n+1 blocks. Even the one-block case closes with a genuine sixth edge. -/
def ring (n : Nat) := chain n (n+1)

def bulk : Nat → List Edge
  | 0 => []
  | i+1 => inside i ++ bulk i

def ports : Nat → List Edge
  | 0 => []
  | i+1 => (i,port) :: ports i

def roster (n : Nat) := bulk n ++ ports n

theorem mem_inside (i j : Nat) (a : Side) :
    (i,a) ∈ inside j ↔ i=j ∧ a≠port := by
  cases a <;> simp [inside]

theorem mem_bulk (i : Nat) (a : Side) (n : Nat) :
    (i,a) ∈ bulk n ↔ i<n ∧ a≠port := by
  induction n with
  | zero => simp [bulk]
  | succ n ih =>
    rw [bulk,List.mem_append,mem_inside,ih,← or_and_right]
    have h : i=n ∨ i<n ↔ i<n+1 := by omega
    rw [h]

theorem mem_ports (i : Nat) (a : Side) (n : Nat) :
    (i,a) ∈ ports n ↔ i<n ∧ a=port := by
  induction n with
  | zero => simp [ports]
  | succ n ih =>
    rw [ports,List.mem_cons,Prod.mk.injEq,ih,← or_and_right]
    have h : i=n ∨ i<n ↔ i<n+1 := by omega
    rw [h]

theorem roster_mem (i : Nat) (a : Side) (n : Nat) :
    (i,a) ∈ roster n ↔ i<n := by
  rw [roster,List.mem_append,mem_ports,mem_bulk,← and_or_left]
  by_cases e : a = port <;> simp [e]

theorem bulk_nd (n : Nat) : (bulk n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_append.mpr ⟨inside_nodup _,ih,?_⟩
    rintro ⟨k,a⟩ h _ m rfl
    have e := ((mem_inside _ _ _).mp h).1
    have l := ((mem_bulk _ _ _).mp m).1
    omega

theorem ports_nd (n : Nat) : (ports n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => simp [ports,mem_ports,ih]

theorem roster_nd (n : Nat) : (roster n).Nodup := by
  refine List.nodup_append.mpr ⟨bulk_nd _,ports_nd _,?_⟩
  rintro ⟨k,a⟩ h _ m rfl
  exact ((mem_bulk _ _ _).mp h).2 ((mem_ports _ _ _).mp m).2

theorem lengths (k n : Nat) :
    (chain k n).length = 4*n ∧ (bulk n).length = 5*n ∧ (ports n).length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [chain,bulk,ports,tile,inside,List.length_append,List.length_cons,
      List.length_nil,ih.1,ih.2.1,ih.2.2,and_true]
    omega

theorem size (n : Nat) :
    (ring n).length = 4*(n+1) ∧ (roster (n+1)).length = 6*(n+1) := by
  obtain ⟨a,u,v⟩ := lengths n (n+1)
  exact ⟨a,by rw [roster,List.length_append,u,v]; omega⟩

end Xinghan.Marked.Diamond

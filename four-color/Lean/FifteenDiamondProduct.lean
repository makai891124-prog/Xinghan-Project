import FifteenDiamondGraph

/-!
局部替换对任意外部因子成立，只须外部不读取这五条内部边。在真实的环上逐段使用，
最后只剩每个共用端口一次求和。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

theorem test_append {S : Type} (l r : List (Star S)) (c : S → P) :
    test (l++r) c = test l c * test r c := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons v l ih =>
    rw [List.cons_append,Branch.multiply,Branch.multiply v l,ih,massoc,
      prodQ (test r _),← massoc]

theorem unaffected (c b : Edge → P) (m : i<n) (j : Nat) :
    test (tile i j) (mix (inside n) b c) = test (tile i j) c := by
  apply test_same
  rw [proper_tile,proper_tile i j c]
  have u : ∀ a, mix (inside n) b c (i,a) = c (i,a) := by
    intro a; simp [mix,other_tile (Nat.ne_of_lt m)]
  have v : mix (inside n) b c (j,port) = c (j,port) := by simp [mix,outside]
  simp only [v,u,fit_values]

theorem unchanged (m : i≤n) (k : Nat) (c b : Edge → P) :
    test (chain k i) (mix (inside n) b c) = test (chain k i) c := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [chain,test_append,test_append _ _ c,unaffected c b m,ih (by omega)]

/-- Any outside factor invariant under the internal assignments can be attached. -/
theorem replace (f : Row Edge) (i j : Nat) (d c : Edge → P)
    (h : ∀ b, f (mix (inside i) b c)=f c) :
    part (inside i) (fun u => test (tile i j) u * f u) d c = out i j d c * f c := by
  have eq : (fun u => test (tile i j) u * f u) = (fun u => f u * test (tile i j) u) :=
    funext fun _ => prodQ _ _
  rw [eq,pull _ _ _ _ _ h,port_value,prodQ]

def value (k : Nat) : Nat → (Edge → P) → Row Edge
  | 0, _, _ => 1
  | i+1, d, c => out i (prev k i) d c * value k i d c

theorem fold (k n : Nat) (d : Edge → P) :
    part (bulk n) (test (chain k n)) d = value k n d := by
  induction n with
  | zero => rw [bulk,part_nil]; rfl
  | succ n ih =>
    have eq : part (inside n) (test (chain k (n+1))) d =
        fun c => out n (prev k n) d c * test (chain k n) c := by
      rw [chain,show test (tile n (prev k n) ++ chain k n) =
        fun c => test (tile n (prev k n)) c * test (chain k n) c from funext (test_append _ _)]
      funext c
      exact replace _ _ _ _ _ (unchanged (Nat.le_refl _) k c)
    rw [bulk,nested,eq]
    funext c
    have off : ∀ b, out n (prev k n) d (mix (bulk n) b c) = out n (prev k n) d c := by
      intro b
      simp [out,mix,mem_bulk]
    rw [pull _ (out n (prev k n) d) _ _ _ off,ih,value]

theorem on_ports (n : Nat) (d : Edge → P) :
    score (ring n) d = read (ports (n+1)) (value n (n+1) d) d := by
  rw [score,Z,Twig.read_perm (all_names n),roster,decompose,ring,fold]

end Xinghan.Marked.Diamond

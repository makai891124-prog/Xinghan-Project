import FifteenCensusTwins

/-!
目标是阻止从未出现的静态解释。认作每段内不换卷，最多分 k 段，空段只作填充。若每个实段都能换入不同的真表而同答，就有伪造这一解释的历史。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
abbrev Route := List Border
abbrev Schedule := List Route

variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def Differs (d : Nat) (X Y : Crowd) := ∃ i<31,X i%d≠Y i%d

def Loose (d : Nat) (X : Crowd) (L : Schedule) :=
  L=[] ∨ ∃ Y,Agree d L X Y ∧ Differs d X Y

def Drift (d : Nat) (X : Crowd) : Nat → Schedule → Prop
  | 0,L => L=[]
  | k+1,L => ∃ P S,L=P++S ∧ Loose d X P ∧ Drift d X k S

def Safe (d : Nat) (X : Crowd) (k : Nat) (L : Schedule) := ¬Drift d X k L
def Solid (d : Nat) (k : Nat) (L : Schedule) := ∀ X,Safe d X k L

theorem weaken (h : Agree d L X Y) (s : ∀ e∈P,e∈L) : Agree d P X Y :=
  ⟨h.1,fun e i => h.2 _ (s e i)⟩

theorem lock (u : L≠[]) (h : Pins d X L) : ¬Loose d X L := by
  rintro (t|⟨Y,a,i,g,b⟩)
  · exact u t
  exact b (h Y a i g)

theorem tight (h : ¬Loose d X L) : L≠[] ∧ Pins d X L := by
  refine ⟨fun e => h (.inl e),?_⟩
  intro Y a i g
  apply Classical.byContradiction
  exact fun b => h (.inr ⟨Y,a,i,g,b⟩)

theorem shorter (h : Loose d X L) (s : ∀ e∈P,e∈L) : Loose d X P := by
  rcases h with rfl|⟨Y,u,w⟩
  · left;cases P with
    | nil => rfl
    | cons e P => exact (List.not_mem_nil (s _ List.mem_cons_self)).elim
  exact .inr ⟨Y,weaken u s,w⟩

theorem unused (k : Nat) : Drift d X k [] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨[],[],rfl,.inl rfl,ih⟩

theorem last (h : Safe d X (n+1) L) : ¬Loose d X L :=
  fun p => h ⟨L,[],(List.append_nil _).symm,p,unused n⟩

theorem one (t : ¬Loose d X L) : Safe d X 1 L := by
  rintro ⟨P,S,a,b,k⟩
  change S=[] at k
  rw [k,List.append_nil] at a
  exact t (a.symm ▸ b)

theorem later (h : Drift d X k (P++S)) : Drift d X k S := by
  induction k generalizing P S with
  | zero =>
    change P++S=[] at h
    simp at h
    exact h.2
  | succ k ih =>
    obtain ⟨L,R,g,b,a⟩ := h
    rcases List.append_eq_append_iff.mp g with ⟨T,rfl,m⟩|⟨T,rfl,rfl⟩
    · exact ⟨T,R,m,shorter b (fun _ j => List.mem_append_right _ j),a⟩
    exact ⟨[],S,rfl,.inl rfl,ih a⟩

end Xinghan.Marked.Listen.Hear.Census.Window

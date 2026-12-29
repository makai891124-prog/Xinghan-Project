import FifteenSelectorPermanence

/-!
总圈数可以先固定。选两条只差一步的真实命令，它们在同一张图上都是最省修复并都有环带信号。完整筛选记录永远同像，图内一盏复原灯却能分开。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

open Xinghan.Boundary (Color)

/-- The sealed graph is specified before the histories are chosen. -/
def Real (n s : Nat) (x : Fin n) (h : 2≤n) (w : History) :=
  let f := trail x w
  w.length=s ∧
    Latitude.Minimum h (k:=s)
      (Latitude.changed f,Latitude.compiled f (true,true)) ∧
    Needle.Signal (Needle.rings n s) (Needle.seam s f) (Needle.tip s f)

theorem real (h : 3≤n) (o : n%2=1) (x : Fin n) (f : w.length=k) :
    Real n k x (by omega) w := by
  subst k
  exact ⟨rfl,real_pair h o x w⟩

theorem same_globe (h : 3≤n) (o : n%2=1) (x : Fin n)
    (d : p<q) (e : ¬Safe p q r k) (s : Nat) (z : k+(r+1)+(n+1)≤s) :
    ∃ w v : History, Real n s x (by omega) w ∧ Real n s x (by omega) v ∧
      SingleChange w v ∧ Blind p q r w v ∧
      ∃ i≤s, ¬(Lit x (true,true) i w ↔ Lit x (true,true) i v) := by
  obtain ⟨a,b,ha,hb,c,f,g⟩ := loss_persists (by omega : 0<n) d e
  obtain ⟨t,u,y⟩ := split_now h g
  let l := s-a.length
  have le : t.length≤l := by unfold l; omega
  have eq : a.length+l=s := by unfold l; omega
  refine ⟨extendTo l t a,extendTo l t b,real h o x ((extend_len rfl le).trans eq),
    real h o x ((extend_len hb le).trans eq),?_,?_,a.length+t.length,by omega,?_⟩
  · obtain ⟨u,z,rfl,rfl⟩ := c
    refine ⟨List.replicate (l-t.length) false ++ t ++ u,z,?_,?_⟩ <;>
      simp only [extendTo,List.append_assoc]
  · intro z
    unfold extendTo
    simpa only [List.append_assoc] using f (z++List.replicate (l-t.length) false++t)
  rw [inside_graph h x _ (w:=a) (k:=a.length) rfl,inside_graph h x _ hb]
  exact y

end Xinghan.Marked.Selector

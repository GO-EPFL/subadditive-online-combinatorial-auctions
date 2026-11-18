import SubadditiveProphet.Budgets.Grid
import SubadditiveProphet.Budgets.ManyRecords

/-! Outward rounding of the exact scalar constants onto the fixed grid. -/
namespace SubadditiveProphet.Budgets.FiveGrid
open Interval Grid

def rGrid : Grid := ⟨367879441,367879442⟩
def cGrid : Grid := ⟨632120558,632120559⟩
def uGrid : Grid := ⟨650943586,650943590⟩
def gGrid : Grid := ⟨554003831,554003836⟩
def hGrid : Grid := ⟨3366271,3366272⟩
def jGrid : Grid := ⟨3933928,3933929⟩

private theorem rGrid_eq : rGrid = fromBox rI := by decide +kernel
private theorem cGrid_eq : cGrid = fromBox cI := by decide +kernel
private theorem uGrid_eq : uGrid = fromBox uI := by decide +kernel
private theorem gGrid_eq : gGrid = fromBox gI := by decide +kernel
private theorem hGrid_eq : hGrid = fromBox hI := by decide +kernel
private theorem jGrid_eq : jGrid = fromBox jMaxI := by decide +kernel

theorem rGrid_in : rGrid.Contains r := rGrid_eq.symm ▸ Grid.Contains.fromBox r_in
theorem cGrid_in : cGrid.Contains c := cGrid_eq.symm ▸ Grid.Contains.fromBox c_in
theorem uGrid_in : uGrid.Contains U := uGrid_eq.symm ▸ Grid.Contains.fromBox u_in
theorem gGrid_in : gGrid.Contains G := gGrid_eq.symm ▸ Grid.Contains.fromBox g_in
theorem hGrid_in : hGrid.Contains H := hGrid_eq.symm ▸ Grid.Contains.fromBox h_in
theorem jGrid_in : jGrid.Contains jMax := jGrid_eq.symm ▸ Grid.Contains.fromBox jMax_in

end SubadditiveProphet.Budgets.FiveGrid

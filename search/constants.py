"""Constants shared by the independent numerical checks."""

from intervals import Interval as I

r = I(-1).exp()
c = 1 - r
T = I("91/500")
eT = (-T).exp()
j0 = I("7/25") * r**3 * c * eT * (1 - eT)
K = r**3 * c / 2
H = r**3 * c**3 / 4 + j0 * T
Z = 2 * r**3 * c - r**4 * (1 - r**2) / 2
D = 2 * Z - r**3 * c
b = r * c**2
dbar = r**3 * c**2
beta = I("22/10000000")
b2 = I("8703/100000000")
ell = I("27/10000")
U = c + b - Z - 3 * dbar - 4 * H - beta
G = 2 * b + c**2 - 6 * dbar - 6 * H - 2 * beta
opening = U + b2
offline = 1 - D - 3 * H + G + 3 * b2
rho = opening / offline

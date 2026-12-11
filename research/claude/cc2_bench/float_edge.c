int printf(char *f, ...);
int main(void) {
	float z = 0.0f, nz = -0.0f, one = 1.0f;
	double dz = 0.0, d1 = 1.0;
	unsigned a = 0;
	printf("%d %d %d %d %d %d\n", one / z > 1e30f, one / nz < -1e30f, d1 / dz > 1e300, (a - 1) > 5u, z == 0.0f, (int)(one / 3.0f * 3000000.0f));
	return 0;
}
